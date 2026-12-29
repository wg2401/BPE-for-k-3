import BpeLean.Defs

/-!
# Counting lemmas, the greedy merge, and the image bridge

* `cnt_spec`: `cnt` is the maximum number of replacements of any partial merge, and the full
  left-to-right merge `fm` achieves it.
* `pack_le_cnt`: any set of pairwise disjoint occurrences of `x y` has at most `cnt x y` elements.
* `Zs`: the positions where greedy's full merge starts a replacement; `tok` maps positions of
  `w` to positions of `fm w`; `img` is the symbol of `fm w` covering a position of `w`.
* `bridge`: a set of surviving cuts of `w` whose images are disjoint and of at most two types
  has at most `D (fm w)` elements.
-/

namespace BPE
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {β : Type*} [DecidableEq β]

/-! ### Lengths -/

theorem PMerge.length_eq {x y z : β} {w w' : List β} {n : ℕ} (h : PMerge x y z w w' n) :
    w'.length + n = w.length := by
  induction h with
  | nil => rfl
  | skip c _ ih => simp only [List.length_cons]; omega
  | merge _ ih => simp only [List.length_cons]; omega

theorem Run.length_eq {w w' : List β} {rs : List (Rule β)} {u : ℕ} (h : Run w rs w' u) :
    w'.length + u = w.length := by
  induction h with
  | nil => rfl
  | cons _ hp _ ih => have := hp.length_eq; omega

/-! ### `cnt` -/

@[simp] theorem cnt_nil (a b : β) : cnt a b ([] : List β) = 0 := by simp [cnt]
@[simp] theorem cnt_single (a b x : β) : cnt a b [x] = 0 := by simp [cnt]
theorem cnt_cons_cons (a b x y : β) (r : List β) :
    cnt a b (x :: y :: r) = if x = a ∧ y = b then cnt a b r + 1 else cnt a b (y :: r) := by
  simp [cnt]

theorem cnt_cons_bounds (a b : β) : ∀ (w : List β) (c : β),
    cnt a b w ≤ cnt a b (c :: w) ∧ cnt a b (c :: w) ≤ cnt a b w + 1
  | [], c => by simp
  | y :: r, c => by
      have ih := cnt_cons_bounds a b r y
      rw [cnt_cons_cons]
      split_ifs <;> omega

theorem cnt_le_cons (a b c : β) (w : List β) : cnt a b w ≤ cnt a b (c :: w) :=
  (cnt_cons_bounds a b w c).1

theorem PMerge.le_cnt {x y z : β} {w w' : List β} {n : ℕ} (h : PMerge x y z w w' n) :
    n ≤ cnt x y w := by
  induction h with
  | nil => simp
  | skip c _ ih => exact le_trans ih (cnt_le_cons x y c _)
  | merge _ ih => rw [cnt_cons_cons]; simp; omega

@[simp] theorem fm_nil (a b z : β) : fm a b z ([] : List β) = [] := by simp [fm]
@[simp] theorem fm_single (a b z x : β) : fm a b z [x] = [x] := by simp [fm]
theorem fm_cons_cons (a b z x y : β) (r : List β) :
    fm a b z (x :: y :: r) = if x = a ∧ y = b then z :: fm a b z r else x :: fm a b z (y :: r) := by
  simp [fm]

theorem fm_pmerge (a b z : β) : ∀ w : List β, PMerge a b z w (fm a b z w) (cnt a b w)
  | [] => by simpa using PMerge.nil
  | [x] => by simpa using PMerge.skip x PMerge.nil
  | x :: y :: r => by
      rw [fm_cons_cons, cnt_cons_cons]
      by_cases h : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h
        simpa using PMerge.merge (fm_pmerge x y z r)
      · simpa [h] using PMerge.skip x (fm_pmerge a b z (y :: r))
termination_by w => w.length

/-- `cnt a b w` is exactly the maximum number of replacements of a partial merge of `(a,b)`. -/
theorem cnt_spec (a b z : β) (w : List β) :
    PMerge a b z w (fm a b z w) (cnt a b w) ∧
      ∀ (w' : List β) (n : ℕ), PMerge a b z w w' n → n ≤ cnt a b w :=
  ⟨fm_pmerge a b z w, fun _ _ h => h.le_cnt⟩

theorem fm_length (a b z : β) (w : List β) : (fm a b z w).length + cnt a b w = w.length :=
  (fm_pmerge a b z w).length_eq

/-! ### Disjoint occurrences -/

theorem card_image_sub (P : Finset ℕ) (d : ℕ) (h : ∀ i ∈ P, d ≤ i) :
    (P.image (· - d)).card = P.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have := h i hi; have := h j hj
  simp only at hij; omega

theorem pack_le_cnt (x y : β) : ∀ (w : List β) (P : Finset ℕ),
    (∀ i ∈ P, w[i]? = some x ∧ w[i+1]? = some y) →
    (∀ i ∈ P, ∀ j ∈ P, i < j → i + 2 ≤ j) → P.card ≤ cnt x y w
  | [], P, h1, _ => by
      rcases P.eq_empty_or_nonempty with hP | ⟨i, hi⟩
      · simp [hP]
      · simpa using (h1 i hi).1
  | [c], P, h1, _ => by
      rcases P.eq_empty_or_nonempty with hP | ⟨i, hi⟩
      · simp [hP]
      · have := (h1 i hi).2; simp at this
  | c :: d :: r, P, h1, h2 => by
      by_cases h0 : 0 ∈ P
      · have hc : c = x := by simpa using (h1 0 h0).1
        have hd : d = y := by simpa using (h1 0 h0).2
        have hge : ∀ i ∈ P.erase 0, 2 ≤ i := by
          intro i hi
          have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
          have := h2 0 h0 i (Finset.mem_of_mem_erase hi) (by omega)
          omega
        have ih := pack_le_cnt x y r ((P.erase 0).image (· - 2))
          (by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            have h2i := hge i hi
            have := h1 i (Finset.mem_of_mem_erase hi)
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
            simpa using this)
          (by
            intro j hj j' hj' hlt
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hj'
            have := hge i hi; have := hge i' hi'
            have := h2 i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi') (by omega)
            omega)
        rw [card_image_sub _ _ hge] at ih
        have hcard := Finset.card_erase_of_mem h0
        rw [cnt_cons_cons, if_pos ⟨hc, hd⟩]
        omega
      · have hge : ∀ i ∈ P, 1 ≤ i := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with h | h
          · subst h; exact absurd hi h0
          · exact h
        have ih := pack_le_cnt x y (d :: r) (P.image (· - 1))
          (by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            have := hge i hi
            have h1' := h1 i hi
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            simpa using h1')
          (by
            intro j hj j' hj' hlt
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hj'
            have := hge i hi; have := hge i' hi'
            have := h2 i hi i' hi' (by omega)
            omega)
        rw [card_image_sub _ _ hge] at ih
        exact le_trans ih (cnt_le_cons x y c _)
termination_by w => w.length

/-- If a pair does not occur adjacently, its count is zero; so legality of a greedy step can be
checked on adjacent pairs only. -/
theorem cnt_pos_adj (a b : β) : ∀ w : List β, 0 < cnt a b w →
    ∃ i, w[i]? = some a ∧ w[i+1]? = some b
  | [] => by simp
  | [x] => by simp
  | x :: y :: r => by
      intro h
      rw [cnt_cons_cons] at h
      by_cases hxy : x = a ∧ y = b
      · exact ⟨0, by simp [hxy.1], by simp [hxy.2]⟩
      · rw [if_neg hxy] at h
        obtain ⟨i, hi⟩ := cnt_pos_adj a b (y :: r) h
        exact ⟨i + 1, by simpa using hi.1, by simpa using hi.2⟩
termination_by w => w.length

theorem legal_of_check (w : List β) (a b : β)
    (h : ∀ p ∈ w.zip w.tail, cnt p.1 p.2 w ≤ cnt a b w) : ∀ x y : β, cnt x y w ≤ cnt a b w := by
  intro x y
  rcases Nat.eq_zero_or_pos (cnt x y w) with h0 | hpos
  · omega
  · obtain ⟨i, hx, hy⟩ := cnt_pos_adj x y w hpos
    have hmem : (x, y) ∈ w.zip w.tail := by
      rw [List.mem_iff_getElem?]
      refine ⟨i, ?_⟩
      rw [List.getElem?_zip_eq_some]
      exact ⟨hx, by simpa using hy⟩
    exact h _ hmem

/-! ### The greedy merge: replacement positions `Zs` -/

/-- Positions where the full left-to-right merge of `(a, b)` starts a replacement. -/
def Zs (a b : β) : List β → Finset ℕ
  | x :: y :: r =>
      if x = a ∧ y = b then insert 0 ((Zs a b r).image (· + 2)) else (Zs a b (y :: r)).image (· + 1)
  | _ => ∅

@[simp] theorem Zs_nil (a b : β) : Zs a b ([] : List β) = ∅ := by simp [Zs]
@[simp] theorem Zs_single (a b x : β) : Zs a b [x] = ∅ := by simp [Zs]

theorem mem_Zs_merge {a b x y : β} {r : List β} (h : x = a ∧ y = b) (i : ℕ) :
    i ∈ Zs a b (x :: y :: r) ↔ i = 0 ∨ (2 ≤ i ∧ i - 2 ∈ Zs a b r) := by
  rw [Zs, if_pos h]
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · right; simpa using hj
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i - 2, h2, by omega⟩

theorem mem_Zs_skip {a b x y : β} {r : List β} (h : ¬(x = a ∧ y = b)) (i : ℕ) :
    i ∈ Zs a b (x :: y :: r) ↔ 1 ≤ i ∧ i - 1 ∈ Zs a b (y :: r) := by
  rw [Zs, if_neg h]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa using hj
  · rintro ⟨h1, h2⟩; exact ⟨i - 1, h2, by omega⟩

theorem Zs_card (a b : β) : ∀ w : List β, (Zs a b w).card = cnt a b w
  | [] => by simp
  | [x] => by simp
  | x :: y :: r => by
      rw [Zs, cnt_cons_cons]
      by_cases h : x = a ∧ y = b
      · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (add_left_injective 2), Zs_card a b r]
      · rw [if_neg h, if_neg h, Finset.card_image_of_injective _ (add_left_injective 1),
          Zs_card a b (y :: r)]
termination_by w => w.length

theorem Zs_occ (a b : β) : ∀ (w : List β) (i : ℕ), i ∈ Zs a b w →
    w[i]? = some a ∧ w[i+1]? = some b
  | [], i, h => by simp at h
  | [x], i, h => by simp at h
  | x :: y :: r, i, h => by
      by_cases hxy : x = a ∧ y = b
      · rw [mem_Zs_merge hxy] at h
        rcases h with rfl | ⟨h1, h2⟩
        · simp [hxy.1, hxy.2]
        · have := Zs_occ a b r (i - 2) h2
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
          simpa using this
      · rw [mem_Zs_skip hxy] at h
        have := Zs_occ a b (y :: r) (i - 1) h.2
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        simpa using this
termination_by w => w.length

theorem Zs_lt (a b : β) (w : List β) (i : ℕ) (h : i ∈ Zs a b w) : i + 1 < w.length := by
  have := (Zs_occ a b w i h).2
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at this
  simp at this

theorem Zs_sep (a b : β) : ∀ (w : List β) (i : ℕ), i ∈ Zs a b w → i + 1 ∉ Zs a b w
  | [], i, h => by simp at h
  | [x], i, h => by simp at h
  | x :: y :: r, i, h => by
      by_cases hxy : x = a ∧ y = b
      · rw [mem_Zs_merge hxy] at h ⊢
        rcases h with rfl | ⟨h1, h2⟩
        · omega
        · rintro (h3 | ⟨_, h4⟩)
          · omega
          · exact Zs_sep a b r (i - 2) h2 (by convert h4 using 1; omega)
      · rw [mem_Zs_skip hxy] at h ⊢
        rintro ⟨_, h4⟩
        exact Zs_sep a b (y :: r) (i - 1) h.2 (by convert h4 using 1; omega)
termination_by w => w.length

/-- Left-to-right maximality: every occurrence of `a b` is replaced, or overlaps the
replacement just before it. -/
theorem Zs_max (a b : β) : ∀ (w : List β) (i : ℕ), w[i]? = some a → w[i+1]? = some b →
    i ∈ Zs a b w ∨ (1 ≤ i ∧ i - 1 ∈ Zs a b w)
  | [], i, h, _ => by simp at h
  | [x], i, _, h => by simp at h
  | x :: y :: r, i, ha, hb => by
      by_cases hxy : x = a ∧ y = b
      · rw [mem_Zs_merge hxy, mem_Zs_merge hxy]
        rcases i with _ | _ | i
        · simp
        · right; simp
        · have := Zs_max a b r i (by simpa using ha) (by simpa using hb)
          rcases this with h | ⟨h1, h2⟩
          · left; right; simpa using h
          · right; refine ⟨by omega, Or.inr ⟨by omega, by rw [show i + 1 + 1 - 1 - 2 = i - 1 by omega]; exact h2⟩⟩
      · rw [mem_Zs_skip hxy, mem_Zs_skip hxy]
        rcases i with _ | i
        · exfalso; apply hxy; simp at ha hb; exact ⟨ha, hb⟩
        · have := Zs_max a b (y :: r) i (by simpa using ha) (by simpa using hb)
          rcases this with h | ⟨h1, h2⟩
          · left; exact ⟨by omega, by simpa using h⟩
          · right; exact ⟨by omega, by omega, by rw [show i + 1 - 1 - 1 = i - 1 by omega]; exact h2⟩
termination_by w => w.length

/-- Characterisation of `Zs`: an occurrence is replaced iff the previous position was not. -/
theorem mem_Zs_iff (a b : β) (w : List β) (i : ℕ) :
    i ∈ Zs a b w ↔ w[i]? = some a ∧ w[i+1]? = some b ∧ ¬(1 ≤ i ∧ i - 1 ∈ Zs a b w) := by
  constructor
  · intro h
    refine ⟨(Zs_occ a b w i h).1, (Zs_occ a b w i h).2, ?_⟩
    rintro ⟨h1, h2⟩
    exact Zs_sep a b w (i - 1) h2 (by convert h using 1; omega)
  · rintro ⟨ha, hb, hn⟩
    rcases Zs_max a b w i ha hb with h | h
    · exact h
    · exact absurd h hn

/-! ### Images in the greedy output -/

/-- Index in `fm a b z w` of the token covering position `i` of `w`. -/
def tok (a b : β) (w : List β) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tok a b w i + if i ∈ Zs a b w then 0 else 1

/-- The symbol of `fm a b z w` covering position `i` of `w`. -/
def img (a b z : β) (w : List β) (i : ℕ) : Option β :=
  if i ∈ Zs a b w ∨ (1 ≤ i ∧ i - 1 ∈ Zs a b w) then some z else w[i]?

theorem tok_mono (a b : β) (w : List β) {i j : ℕ} (h : i ≤ j) : tok a b w i ≤ tok a b w j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h' | h'
      · have := ih (by omega); simp only [tok]; split_ifs <;> omega
      · have : i = j + 1 := by omega
        subst this; rfl

theorem tok_add_two (a b : β) (w : List β) (i : ℕ) : tok a b w i + 1 ≤ tok a b w (i + 2) := by
  simp only [tok]
  have := Zs_sep a b w i
  by_cases h : i ∈ Zs a b w
  · have h' := this h; simp [h, h']
  · simp [h]

theorem tok_merge {a b x y : β} {r : List β} (h : x = a ∧ y = b) :
    ∀ i, tok a b (x :: y :: r) (i + 2) = tok a b r i + 1
  | 0 => by
      have h0 : (0 : ℕ) ∈ Zs a b (x :: y :: r) := (mem_Zs_merge h 0).mpr (Or.inl rfl)
      have h1 : (1 : ℕ) ∉ Zs a b (x :: y :: r) := by rw [mem_Zs_merge h]; omega
      simp [tok, h0, h1]
  | i + 1 => by
      have ih := tok_merge (r := r) h i
      have hm : i + 2 ∈ Zs a b (x :: y :: r) ↔ i ∈ Zs a b r := by
        rw [mem_Zs_merge h]; constructor
        · rintro (h | ⟨_, h⟩); · omega
          · simpa using h
        · intro h; right; exact ⟨by omega, by simpa using h⟩
      show tok a b (x :: y :: r) (i + 2) + (if i + 2 ∈ Zs a b (x :: y :: r) then 0 else 1) =
        tok a b r i + (if i ∈ Zs a b r then 0 else 1) + 1
      rw [ih]
      by_cases hi : i ∈ Zs a b r
      · rw [if_pos (hm.mpr hi), if_pos hi]
      · rw [if_neg (mt hm.mp hi), if_neg hi]

theorem tok_skip {a b x y : β} {r : List β} (h : ¬(x = a ∧ y = b)) :
    ∀ i, tok a b (x :: y :: r) (i + 1) = tok a b (y :: r) i + 1
  | 0 => by
      have h0 : (0 : ℕ) ∉ Zs a b (x :: y :: r) := by rw [mem_Zs_skip h]; omega
      simp [tok, h0]
  | i + 1 => by
      have ih := tok_skip (r := r) h i
      have hm : i + 1 ∈ Zs a b (x :: y :: r) ↔ i ∈ Zs a b (y :: r) := by
        rw [mem_Zs_skip h]; constructor
        · rintro ⟨_, h⟩; simpa using h
        · intro h; exact ⟨by omega, by simpa using h⟩
      show tok a b (x :: y :: r) (i + 1) + (if i + 1 ∈ Zs a b (x :: y :: r) then 0 else 1) =
        tok a b (y :: r) i + (if i ∈ Zs a b (y :: r) then 0 else 1) + 1
      rw [ih]
      by_cases hi : i ∈ Zs a b (y :: r)
      · rw [if_pos (hm.mpr hi), if_pos hi]
      · rw [if_neg (mt hm.mp hi), if_neg hi]

theorem img_eq_of_iff {a b z : β} {w w' : List β} {i i' : ℕ}
    (hc : (i ∈ Zs a b w ∨ (1 ≤ i ∧ i - 1 ∈ Zs a b w)) ↔ (i' ∈ Zs a b w' ∨ (1 ≤ i' ∧ i' - 1 ∈ Zs a b w')))
    (hl : w[i]? = w'[i']?) : img a b z w i = img a b z w' i' := by
  unfold img
  by_cases h : i' ∈ Zs a b w' ∨ (1 ≤ i' ∧ i' - 1 ∈ Zs a b w')
  · rw [if_pos (hc.mpr h), if_pos h]
  · rw [if_neg (mt hc.mp h), if_neg h, hl]

theorem tok_get (a b z : β) : ∀ (w : List β) (i : ℕ), i < w.length →
    (fm a b z w)[tok a b w i]? = img a b z w i
  | [], i, h => by simp at h
  | [x], i, h => by
      have : i = 0 := by simpa using h
      subst this; simp [tok, img]
  | x :: y :: r, i, hi => by
      by_cases hxy : x = a ∧ y = b
      · rw [fm_cons_cons, if_pos hxy]
        have h0 : (0 : ℕ) ∈ Zs a b (x :: y :: r) := (mem_Zs_merge hxy 0).mpr (Or.inl rfl)
        rcases i with _ | _ | i
        · simp [tok, img, h0]
        · simp [tok, img, h0]
        · rw [tok_merge hxy]
          have ih := tok_get a b z r i (by simp at hi; omega)
          rw [List.getElem?_cons_succ, ih]
          symm
          apply img_eq_of_iff _ (by simp)
          rw [mem_Zs_merge hxy, mem_Zs_merge hxy]
          constructor
          · rintro ((h | ⟨_, h⟩) | ⟨_, h | ⟨_, h⟩⟩)
            · omega
            · left; simpa using h
            · omega
            · right
              have e : i + 1 + 1 - 1 - 2 = i - 1 := by omega
              rw [e] at h; exact ⟨by omega, h⟩
          · rintro (h | ⟨h1, h⟩)
            · left; right; exact ⟨by omega, by simpa using h⟩
            · right
              have e : i + 1 + 1 - 1 - 2 = i - 1 := by omega
              refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
              rw [e]; exact h
      · rw [fm_cons_cons, if_neg hxy]
        rcases i with _ | i
        · have h0 : (0 : ℕ) ∉ Zs a b (x :: y :: r) := by rw [mem_Zs_skip hxy]; omega
          simp [tok, img, h0]
        · rw [tok_skip hxy]
          have ih := tok_get a b z (y :: r) i (by simp at hi ⊢; omega)
          rw [List.getElem?_cons_succ, ih]
          symm
          apply img_eq_of_iff _ (by simp)
          rw [mem_Zs_skip hxy, mem_Zs_skip hxy]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, _, h⟩)
            · left; simpa using h
            · right; exact ⟨by omega, by rw [show i - 1 = i + 1 - 1 - 1 by omega]; exact h⟩
          · rintro (h | ⟨h1, h⟩)
            · left; exact ⟨by omega, by simpa using h⟩
            · right; exact ⟨by omega, by omega, by rw [show i + 1 - 1 - 1 = i - 1 by omega]; exact h⟩
termination_by w => w.length

theorem img_ne_none (a b z : β) (w : List β) (i : ℕ) (h : i < w.length) : img a b z w i ≠ none := by
  unfold img; split_ifs
  · simp
  · simp [List.getElem?_eq_getElem h]

/-! ### Packings and `D` -/

theorem IsPack2.card_le_length {t : List β} {P : Finset ℕ} (h : IsPack2 t P) :
    P.card ≤ t.length := by
  have : P ⊆ Finset.range t.length := by
    intro i hi; have := h.1 i hi; simp; omega
  simpa using Finset.card_le_card this

theorem le_D {t : List β} {P : Finset ℕ} (h : IsPack2 t P) : P.card ≤ D t := by
  classical
  unfold D
  exact Nat.le_findGreatest h.card_le_length ⟨P, h, rfl⟩

theorem D_spec (t : List β) : ∃ P, IsPack2 t P ∧ P.card = D t := by
  classical
  unfold D
  exact Nat.findGreatest_spec (P := fun n => ∃ P, IsPack2 t P ∧ P.card = n) (Nat.zero_le _)
    ⟨∅, ⟨by simp, by simp, ⟨(none, none), (none, none), by simp⟩⟩, rfl⟩

/-- **Bridge.** A set `Q` of cuts of `w` (cut `m` lies between positions `m-1` and `m`) that
survive greedy's merge, whose images in `fm a b z w` are pairwise disjoint and of at most two
types, has at most `D (fm a b z w)` elements. -/
theorem bridge (a b z : β) (w : List β) (Q : Finset ℕ)
    (h1 : ∀ m ∈ Q, 1 ≤ m ∧ m < w.length ∧ m - 1 ∉ Zs a b w)
    (h2 : ∀ m ∈ Q, ∀ m' ∈ Q, m < m' → m + 1 < m' ∧ (m' = m + 2 → m ∉ Zs a b w))
    (τ₁ τ₂ : Option β × Option β)
    (h3 : ∀ m ∈ Q, (img a b z w (m - 1), img a b z w m) = τ₁ ∨
      (img a b z w (m - 1), img a b z w m) = τ₂) :
    Q.card ≤ D (fm a b z w) := by
  set t := fm a b z w
  have hsucc : ∀ m ∈ Q, tok a b w m = tok a b w (m - 1) + 1 := by
    intro m hm
    obtain ⟨hm1, _, hz⟩ := h1 m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [tok, Nat.add_sub_cancel] at hz ⊢
    simp [hz]
  have hgap : ∀ m ∈ Q, ∀ m' ∈ Q, m < m' → tok a b w (m - 1) + 2 ≤ tok a b w (m' - 1) := by
    intro m hm m' hm' hlt
    obtain ⟨hlt1, hz⟩ := h2 m hm m' hm' hlt
    have e := hsucc m hm
    obtain ⟨hm1, _, _⟩ := h1 m hm
    rcases Nat.lt_or_ge (m + 2) m' with h | h
    · have := tok_add_two a b w m
      have := tok_mono a b w (show m + 2 ≤ m' - 1 by omega)
      omega
    · have hm' : m' = m + 2 := by omega
      have hz' := hz hm'
      have : tok a b w (m + 1) = tok a b w m + 1 := by simp [tok, hz']
      rw [show m' - 1 = m + 1 by omega, this]; omega
  have hget : ∀ i, i < w.length → t[tok a b w i]? = img a b z w i := fun i hi => tok_get a b z w i hi
  let P := Q.image (fun m => tok a b w (m - 1))
  have hinj : Set.InjOn (fun m => tok a b w (m - 1)) Q := by
    intro m hm m' hm' he
    simp only at he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hgap m hm m' hm' h; omega
    · have := hgap m' hm' m hm h; omega
  have hcard : P.card = Q.card := Finset.card_image_of_injOn hinj
  have hpack : IsPack2 t P := by
    refine ⟨?_, ?_, τ₁, τ₂, ?_⟩
    · intro i hi
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, hmlt, _⟩ := h1 m hm
      have e := hget m hmlt
      rw [hsucc m hm] at e
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at e
      exact img_ne_none a b z w m hmlt e.symm
    · intro i hi j hj hij
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hj
      rcases Nat.lt_trichotomy m m' with h | h | h
      · exact hgap m hm m' hm' h
      · subst h; omega
      · have := hgap m' hm' m hm h; omega
    · intro i hi
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, hmlt, _⟩ := h1 m hm
      have e1 := hget (m - 1) (by omega)
      have e2 := hget m hmlt
      rw [hsucc m hm] at e2
      rw [e1, e2]
      exact h3 m hm
  rw [← hcard]; exact le_D hpack

/-- The value of `img` at a position: `z` if covered by greedy, else the letter. -/
theorem img_of_cov {a b z : β} {w : List β} {i : ℕ}
    (h : i ∈ Zs a b w ∨ (1 ≤ i ∧ i - 1 ∈ Zs a b w)) : img a b z w i = some z := by
  simp [img, h]

theorem img_of_not_cov {a b z : β} {w : List β} {i : ℕ}
    (h : ¬(i ∈ Zs a b w ∨ (1 ≤ i ∧ i - 1 ∈ Zs a b w))) : img a b z w i = w[i]? := by
  simp only [img]; rw [if_neg h]

theorem img_cases (a b z : β) (w : List β) (i : ℕ) : img a b z w i = some z ∨ img a b z w i = w[i]? := by
  unfold img; split_ifs <;> simp

/-- A two-type packing has at most twice the maximum count. -/
theorem pack_le_two_mu {t : List β} {P : Finset ℕ} (hP : IsPack2 t P) {h : ℕ}
    (hmax : ∀ x y : β, cnt x y t ≤ h) : P.card ≤ 2 * h := by
  obtain ⟨hlen, hsep, τ₁, τ₂, hty⟩ := hP
  have hsub : P ⊆ P.filter (fun i => (t[i]?, t[i+1]?) = τ₁) ∪ P.filter (fun i => (t[i]?, t[i+1]?) = τ₂) := by
    intro i hi; rcases hty i hi with h | h <;> simp [hi, h]
  have one : ∀ τ : Option β × Option β, (P.filter (fun i => (t[i]?, t[i+1]?) = τ)).card ≤ h := by
    intro τ
    rcases (P.filter (fun i => (t[i]?, t[i+1]?) = τ)).eq_empty_or_nonempty with he | ⟨i0, hi0⟩
    · simp [he]
    · obtain ⟨hi0P, hτ⟩ := Finset.mem_filter.mp hi0
      have hl := hlen i0 hi0P
      obtain ⟨u, hu⟩ : ∃ u, t[i0]? = some u := ⟨t[i0], by simp⟩
      obtain ⟨v, hv⟩ : ∃ v, t[i0+1]? = some v := ⟨t[i0+1], by simp⟩
      have hτ' : τ = (some u, some v) := by rw [← hτ, hu, hv]
      calc _ ≤ cnt u v t := by
            apply pack_le_cnt
            · intro i hi
              obtain ⟨_, he⟩ := Finset.mem_filter.mp hi
              rw [hτ'] at he; simp only [Prod.mk.injEq] at he; exact he
            · intro i hi j hj hij
              exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        _ ≤ h := hmax u v
  calc P.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ h + h := Nat.add_le_add (one τ₁) (one τ₂)
    _ = 2 * h := by ring

end BPE
