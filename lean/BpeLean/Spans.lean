import BpeLean.Count

/-!
# From comparator runs to span data

A comparator run is simulated on *annotated tokens* `(symbol, spelling)`, where spellings are
factors of the original string.  This yields `SpanData`: for every rule, its fixed output
spelling `W r`, the junction offset `o r`, and the set `S r` of start positions of its
replacements in the original string, together with the structural facts used by the recovery
proof.  No property of optimal sequences is assumed: these facts hold for every run.
-/

namespace BPE
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {β : Type*} [DecidableEq β]

/-- Abstract data of a sequence of `k` partial merges acting on `w`. -/
structure SpanData (w : List β) where
  k : ℕ
  W : ℕ → List β
  o : ℕ → ℕ
  S : ℕ → Finset ℕ
  /-- every replacement of rule `r` covers a copy of the fixed word `W r` -/
  occ : ∀ r < k, ∀ p ∈ S r, 2 ≤ (W r).length ∧ 1 ≤ o r ∧ o r < (W r).length ∧
      ∀ i < (W r).length, w[p + i]? = (W r)[i]?
  /-- copies made by one rule are disjoint -/
  sep : ∀ r < k, ∀ p ∈ S r, ∀ q ∈ S r, p < q → p + (W r).length ≤ q
  /-- two-letter replacements of different rules are disjoint -/
  ll : ∀ r < k, ∀ r' < k, r ≠ r' → (W r).length = 2 → (W r').length = 2 →
      ∀ p ∈ S r, ∀ q ∈ S r', p + 2 ≤ q ∨ q + 2 ≤ p
  /-- junctions of different rules are distinct cuts -/
  junc : ∀ r < k, ∀ r' < k, r ≠ r' → ∀ p ∈ S r, ∀ q ∈ S r', p + o r ≠ q + o r'
  /-- with at most two `xx`-junction rules, no five consecutive `x`'s have all four inner cuts
  used as junctions -/
  run5 : ∀ x : β, ((Finset.range k).filter (fun r => (S r).Nonempty ∧
      (W r)[o r - 1]? = some x ∧ (W r)[o r]? = some x)).card ≤ 2 →
      ∀ m, 1 ≤ m → (∀ i < 5, w[m - 1 + i]? = some x) →
      ∃ i < 4, ∀ r < k, ∀ p ∈ S r, p + o r ≠ m + i

/-- Total number of replacements. -/
def SpanData.util {w : List β} (sd : SpanData w) : ℕ := ∑ r ∈ Finset.range sd.k, (sd.S r).card

/-! ### Annotated tokens -/

/-- Concatenated spellings. -/
def jn (cs : List (β × List β)) : List β := (cs.map Prod.snd).flatten

@[simp] theorem jn_nil : jn ([] : List (β × List β)) = [] := rfl
@[simp] theorem jn_cons (e : β × List β) (cs : List (β × List β)) : jn (e :: cs) = e.2 ++ jn cs := by
  simp [jn]

/-- Right ends of the tokens (cuts), starting from offset `off`. -/
def ends : ℕ → List (β × List β) → Finset ℕ
  | _, [] => ∅
  | off, e :: cs => insert (off + e.2.length) (ends (off + e.2.length) cs)

@[simp] theorem ends_nil (off : ℕ) : ends off ([] : List (β × List β)) = ∅ := rfl
@[simp] theorem ends_cons (off : ℕ) (e : β × List β) (cs : List (β × List β)) :
    ends off (e :: cs) = insert (off + e.2.length) (ends (off + e.2.length) cs) := rfl

theorem ends_gt : ∀ (cs : List (β × List β)) (off : ℕ), (∀ e ∈ cs, e.2 ≠ []) →
    ∀ v ∈ ends off cs, off < v
  | [], _, _, v, hv => by simp at hv
  | e :: cs, off, hne, v, hv => by
      have he : e.2.length ≠ 0 := by simpa using hne e (by simp)
      rw [ends_cons, Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · omega
      · have := ends_gt cs (off + e.2.length) (fun e' he' => hne e' (by simp [he'])) v hv
        omega

/-- Symbols determine spellings. -/
def SymOK (cs : List (β × List β)) : Prop := ∀ e ∈ cs, ∀ e' ∈ cs, e.1 = e'.1 → e.2 = e'.2

/-- Spelling of (the first token with) symbol `x`. -/
def spOf (cs : List (β × List β)) (x : β) : List β :=
  ((cs.find? (fun e => e.1 = x)).map Prod.snd).getD []

theorem spOf_eq {cs : List (β × List β)} (hs : SymOK cs) {e : β × List β} (he : e ∈ cs) {x : β}
    (hx : e.1 = x) : e.2 = spOf cs x := by
  unfold spOf
  have hsome : (cs.find? (fun e => e.1 = x)).isSome := by
    rw [List.find?_isSome]; exact ⟨e, he, by simp [hx]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  rw [he']
  have hmem := List.mem_of_find?_eq_some he'
  have hp : e'.1 = x := by simpa using List.find?_some he'
  simp only [Option.map_some, Option.getD_some]
  exact hs e he e' hmem (by rw [hx, hp])

/-! ### Simulation of one partial merge -/

theorem lift {x y z : β} {c c' : List β} {n : ℕ} (h : PMerge x y z c c' n) :
    ∀ (cs : List (β × List β)) (SX SY : List β) (off : ℕ),
    cs.map Prod.fst = c → (∀ e ∈ cs, e.2 ≠ []) →
    (∀ e ∈ cs, e.1 = x → e.2 = SX) → (∀ e ∈ cs, e.1 = y → e.2 = SY) →
    ∃ (cs' : List (β × List β)) (S : Finset ℕ),
      cs'.map Prod.fst = c' ∧ jn cs' = jn cs ∧ (∀ e ∈ cs', e.2 ≠ []) ∧
      (∀ e ∈ cs', e ∈ cs ∨ (e = (z, SX ++ SY) ∧ S.Nonempty ∧
          (∃ e1 ∈ cs, e1.1 = x) ∧ (∃ e2 ∈ cs, e2.1 = y))) ∧
      S.card = n ∧
      (∀ p ∈ S, off ≤ p ∧ SX ≠ [] ∧ SY ≠ [] ∧
         ∀ i < (SX ++ SY).length, (jn cs)[p - off + i]? = (SX ++ SY)[i]?) ∧
      (∀ p ∈ S, ∀ q ∈ S, p < q → p + (SX ++ SY).length ≤ q) ∧
      ends off cs' = ends off cs \ S.image (· + SX.length) ∧
      (∀ p ∈ S, (p = off ∨ p ∈ ends off cs) ∧ p + SX.length ∈ ends off cs ∧
         p + (SX ++ SY).length ∈ ends off cs) := by
  induction h with
  | nil =>
      intro cs SX SY off hc _ _ _
      have : cs = [] := by simpa using hc
      subst this
      exact ⟨[], ∅, rfl, rfl, by simp, by simp, rfl, by simp, by simp, by simp, by simp⟩
  | @skip c0 w w' n h' ih =>
      intro cs SX SY off hc hne hx hy
      obtain ⟨e0, cs₀, rfl, he0, hc₀⟩ : ∃ e0 cs₀, cs = e0 :: cs₀ ∧ e0.1 = c0 ∧ cs₀.map Prod.fst = w := by
        cases cs with
        | nil => simp at hc
        | cons e0 cs₀ => simp at hc; exact ⟨e0, cs₀, rfl, hc.1, hc.2⟩
      have hne₀ : ∀ e ∈ cs₀, e.2 ≠ [] := fun e he => hne e (by simp [he])
      have hlen0 : e0.2.length ≠ 0 := by simpa using hne e0 (by simp)
      obtain ⟨cs₀', S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih cs₀ SX SY (off + e0.2.length) hc₀ hne₀ (fun e he => hx e (by simp [he]))
          (fun e he => hy e (by simp [he]))
      refine ⟨e0 :: cs₀', S, by simp [h1, he0], by simp [h2], ?_, ?_, h5, ?_, h7, ?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | he
        · exact hne e (by simp)
        · exact h3 e he
      · intro e he; simp at he; rcases he with rfl | he
        · left; simp
        · rcases h4 e he with h | ⟨h, hS, ⟨e1, he1, hx1⟩, ⟨e2, he2, hy2⟩⟩
          · left; simp [h]
          · right; exact ⟨h, hS, ⟨e1, by simp [he1], hx1⟩, ⟨e2, by simp [he2], hy2⟩⟩
      · intro p hp
        obtain ⟨hoff, hX, hY, hocc⟩ := h6 p hp
        refine ⟨by omega, hX, hY, fun i hi => ?_⟩
        rw [jn_cons, List.getElem?_append_right (by omega)]
        rw [← hocc i hi]; congr 1; omega
      · -- ends
        have hX : ∀ p ∈ S, SX ≠ [] := fun p hp => (h6 p hp).2.1
        rw [ends_cons, ends_cons, h8]
        ext v
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨hv, hn⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            rintro ⟨p, hp, hpv⟩
            have := (h6 p hp).1
            have := hX p hp
            have : SX.length ≠ 0 := by simpa using this
            omega
          · exact ⟨Or.inr hv, hn⟩
        · rintro ⟨rfl | hv, hn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hv, hn⟩
      · intro p hp
        obtain ⟨hA, hB, hC⟩ := h9 p hp
        rw [ends_cons]
        refine ⟨?_, Finset.mem_insert_of_mem hB, Finset.mem_insert_of_mem hC⟩
        rcases hA with h | h
        · right; rw [h]; exact Finset.mem_insert_self _ _
        · right; exact Finset.mem_insert_of_mem h
  | @merge w w' n h' ih =>
      intro cs SX SY off hc hne hx hy
      obtain ⟨e1, e2, cs₀, rfl, he1, he2, hc₀⟩ : ∃ e1 e2 cs₀, cs = e1 :: e2 :: cs₀ ∧ e1.1 = x ∧
          e2.1 = y ∧ cs₀.map Prod.fst = w := by
        rcases cs with _ | ⟨e1, _ | ⟨e2, cs₀⟩⟩
        · simp at hc
        · simp at hc
        · simp at hc; exact ⟨e1, e2, cs₀, rfl, hc.1, hc.2.1, hc.2.2⟩
      have hSX : e1.2 = SX := hx e1 (by simp) he1
      have hSY : e2.2 = SY := hy e2 (by simp) he2
      have hX : SX ≠ [] := hSX ▸ hne e1 (by simp)
      have hY : SY ≠ [] := hSY ▸ hne e2 (by simp)
      have hXl : SX.length ≠ 0 := by simpa using hX
      have hYl : SY.length ≠ 0 := by simpa using hY
      have hne₀ : ∀ e ∈ cs₀, e.2 ≠ [] := fun e he => hne e (by simp [he])
      obtain ⟨cs₀', S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih cs₀ SX SY (off + SX.length + SY.length) hc₀ hne₀ (fun e he => hx e (by simp [he]))
          (fun e he => hy e (by simp [he]))
      have hoffS : off ∉ S := fun hm => by have := (h6 off hm).1; omega
      refine ⟨(z, SX ++ SY) :: cs₀', insert off S, by simp [h1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h2, hSX, hSY]
      · intro e he; simp at he; rcases he with rfl | he
        · simp [hX]
        · exact h3 e he
      · intro e he; simp at he; rcases he with rfl | he
        · right; exact ⟨rfl, ⟨off, by simp⟩, ⟨e1, by simp, he1⟩, ⟨e2, by simp, he2⟩⟩
        · rcases h4 e he with h | ⟨h, hS, ⟨e1', he1', hx1⟩, ⟨e2', he2', hy2⟩⟩
          · left; simp [h]
          · right; exact ⟨h, ⟨off, by simp⟩, ⟨e1', by simp [he1'], hx1⟩, ⟨e2', by simp [he2'], hy2⟩⟩
      · rw [Finset.card_insert_of_notMem hoffS, h5]
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · refine ⟨le_refl _, hX, hY, fun i hi => ?_⟩
          rw [jn_cons, jn_cons, hSX, hSY, Nat.sub_self, Nat.zero_add, ← List.append_assoc,
            List.getElem?_append_left hi]
        · obtain ⟨hoff, _, _, hocc⟩ := h6 p hp
          refine ⟨by omega, hX, hY, fun i hi => ?_⟩
          rw [jn_cons, jn_cons, hSX, hSY, ← List.append_assoc,
            List.getElem?_append_right (by simp; omega)]
          rw [← hocc i hi]; congr 1; simp; omega
      · intro p hp q hq hpq
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · omega
        · have := (h6 q hq).1; simp; omega
        · have := (h6 p hp).1; omega
        · exact h7 p hp q hq hpq
      · have e8 : ends (off + (z, SX ++ SY).2.length) cs₀' =
            ends (off + SX.length + SY.length) cs₀ \ S.image (· + SX.length) := by
          simp only [List.length_append, ← Nat.add_assoc]; exact h8
        rw [ends_cons, ends_cons, ends_cons, e8, hSX, hSY]
        dsimp only
        have hgt := ends_gt cs₀ (off + SX.length + SY.length) hne₀
        ext v
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image, List.length_append]
        constructor
        · rintro (hv | ⟨hv, hn⟩)
          · refine ⟨Or.inr (Or.inl (by omega)), ?_⟩
            rintro ⟨p, hp, hpv⟩
            rcases hp with rfl | hp
            · omega
            · have := (h6 p hp).1; omega
          · have := hgt v hv
            refine ⟨Or.inr (Or.inr hv), ?_⟩
            rintro ⟨p, hp, hpv⟩
            rcases hp with rfl | hp
            · omega
            · exact hn ⟨p, hp, hpv⟩
        · rintro ⟨hv | hv | hv, hn⟩
          · exact absurd ⟨off, Or.inl rfl, hv.symm⟩ hn
          · left; omega
          · right; exact ⟨hv, fun ⟨p, hp, hpv⟩ => hn ⟨p, Or.inr hp, hpv⟩⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        simp only [ends_cons, hSX, hSY, Finset.mem_insert, List.length_append]
        rcases hp with rfl | hp
        · exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inl (by omega))⟩
        · obtain ⟨hA, hB, hC⟩ := h9 p hp
          simp only [List.length_append] at hC
          refine ⟨Or.inr (Or.inr ?_), Or.inr (Or.inr hB), Or.inr (Or.inr hC)⟩
          rcases hA with h | h
          · left; omega
          · right; exact h

/-! ### Runs of an `x` -/

/-- `l` contains `n` consecutive copies of `x`. -/
def hasRun (x : β) (l : List β) (n : ℕ) : Prop := ∃ j, ∀ i < n, l[j + i]? = some x

theorem hasRun.mono {x : β} {l : List β} {n m : ℕ} (h : hasRun x l n) (hm : m ≤ n) : hasRun x l m := by
  obtain ⟨j, hj⟩ := h; exact ⟨j, fun i hi => hj i (by omega)⟩

theorem hasRun_append_cases {x : β} {l1 l2 : List β} {n : ℕ} (h : hasRun x (l1 ++ l2) n) :
    hasRun x l1 n ∨ hasRun x l2 n ∨
      (∃ i j, 0 < i ∧ 0 < j ∧ i + j = n ∧ hasRun x l1 i ∧ hasRun x l2 j ∧
        (l1 ++ l2)[l1.length - 1]? = some x ∧ (l1 ++ l2)[l1.length]? = some x) := by
  obtain ⟨j, hj⟩ := h
  rcases Nat.lt_or_ge l1.length (j + n) with h1 | h1
  · rcases Nat.lt_or_ge j l1.length with h2 | h2
    · right; right
      refine ⟨l1.length - j, j + n - l1.length, by omega, by omega, by omega, ⟨j, fun i hi => ?_⟩,
        ⟨0, fun i hi => ?_⟩, ?_, ?_⟩
      · have := hj i (by omega); rwa [List.getElem?_append_left (by omega)] at this
      · have := hj (l1.length - j + i) (by omega)
        rw [List.getElem?_append_right (by omega)] at this
        rw [← this]; congr 1; omega
      · have := hj (l1.length - 1 - j) (by omega); rwa [show j + (l1.length - 1 - j) = l1.length - 1 by omega] at this
      · have := hj (l1.length - j) (by omega); rwa [show j + (l1.length - j) = l1.length by omega] at this
    · right; left
      refine ⟨j - l1.length, fun i hi => ?_⟩
      have := hj i hi
      rw [List.getElem?_append_right (by omega)] at this
      rw [← this]; congr 1; omega
  · left
    exact ⟨j, fun i hi => by have := hj i hi; rwa [List.getElem?_append_left (by omega)] at this⟩

theorem noRun_merge {x : β} {SX SY : List β} {d : ℕ}
    (h1 : ¬ hasRun x SX (2 ^ d + 1)) (h2 : ¬ hasRun x SY (2 ^ d + 1)) :
    ¬ hasRun x (SX ++ SY) (2 ^ (d + (if (SX ++ SY)[SX.length - 1]? = some x ∧
        (SX ++ SY)[SX.length]? = some x then 1 else 0)) + 1) := by
  intro h
  by_cases hj : (SX ++ SY)[SX.length - 1]? = some x ∧ (SX ++ SY)[SX.length]? = some x
  · rw [if_pos hj] at h
    rcases hasRun_append_cases h with h | h | ⟨i, j, _, _, hij, hi, hjj, _⟩
    · exact h1 (h.mono (by rw [pow_succ]; omega))
    · exact h2 (h.mono (by rw [pow_succ]; omega))
    · rw [pow_succ] at hij
      rcases Nat.lt_or_ge i (2 ^ d + 1) with hi' | hi'
      · rcases Nat.lt_or_ge j (2 ^ d + 1) with hj' | hj'
        · omega
        · exact h2 (hjj.mono hj')
      · exact h1 (hi.mono hi')
  · rw [if_neg hj, Nat.add_zero] at h
    rcases hasRun_append_cases h with h | h | ⟨i, j, _, _, _, _, _, ha, hb⟩
    · exact h1 h
    · exact h2 h
    · exact hj ⟨ha, hb⟩

/-- An interval of positions containing no token end strictly inside lies in one token. -/
theorem interval_in_tok : ∀ (cs : List (β × List β)) (off lo L : ℕ), off ≤ lo →
    lo + L ≤ off + (jn cs).length → 0 < L →
    (∀ v ∈ ends off cs, ¬(lo < v ∧ v < lo + L)) →
    ∃ e ∈ cs, ∃ j, ∀ i < L, e.2[j + i]? = (jn cs)[lo - off + i]?
  | [], off, lo, L, h1, h2, h3, _ => by simp at h2; omega
  | e :: cs, off, lo, L, h1, h2, h3, h4 => by
      rcases Nat.lt_or_ge (off + e.2.length) (lo + L) with hA | hA
      · rcases Nat.lt_or_ge lo (off + e.2.length) with hB | hB
        · exact absurd ⟨hB, hA⟩ (h4 _ (by simp))
        · obtain ⟨e', he', j, hj⟩ := interval_in_tok cs (off + e.2.length) lo L hB
            (by simp at h2; omega) h3 (fun v hv => h4 v (by simp [hv]))
          refine ⟨e', by simp [he'], j, fun i hi => ?_⟩
          rw [hj i hi, jn_cons, List.getElem?_append_right (by omega)]
          congr 1; omega
      · refine ⟨e, by simp, lo - off, fun i hi => ?_⟩
        rw [jn_cons, List.getElem?_append_left (by omega)]

/-! ### Simulation of a whole run -/

theorem card_filter_range_succ (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (n + 1)).filter P).card =
      ((Finset.range n).filter (fun r => P (r + 1))).card + (if P 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']

theorem run_span {c : List β} {rs : List (Rule β)} {c' : List β} {u : ℕ} (h : Run c rs c' u) :
    ∀ (w : List β) (cs : List (β × List β)), cs.map Prod.fst = c → jn cs = w →
    (∀ e ∈ cs, e.2 ≠ []) → SymOK cs →
    ∃ (W : ℕ → List β) (o : ℕ → ℕ) (S : ℕ → Finset ℕ) (C : ℕ → Finset ℕ)
      (csf : List (β × List β)),
      C 0 = ends 0 cs ∧
      (∀ r < rs.length, C (r + 1) = C r \ (S r).image (· + o r)) ∧
      (∀ r < rs.length, ∀ p ∈ S r, 2 ≤ (W r).length ∧ 1 ≤ o r ∧ o r < (W r).length ∧
        (∀ i < (W r).length, w[p + i]? = (W r)[i]?) ∧ (p = 0 ∨ p ∈ C r) ∧ p + o r ∈ C r ∧
        p + (W r).length ∈ C r) ∧
      (∀ r < rs.length, ∀ p ∈ S r, ∀ q ∈ S r, p < q → p + (W r).length ≤ q) ∧
      u = ∑ r ∈ Finset.range rs.length, (S r).card ∧
      C rs.length = ends 0 csf ∧ jn csf = w ∧ (∀ e ∈ csf, e.2 ≠ []) ∧
      (∀ (x : β) (d : ℕ), (∀ e ∈ cs, ¬ hasRun x e.2 (2 ^ d + 1)) →
        ∀ e ∈ csf, ¬ hasRun x e.2 (2 ^ (d + ((Finset.range rs.length).filter (fun r =>
          (S r).Nonempty ∧ (W r)[o r - 1]? = some x ∧ (W r)[o r]? = some x)).card) + 1)) := by
  induction h with
  | nil c =>
      intro w cs hc hw hne hs
      refine ⟨fun _ => [], fun _ => 0, fun _ => ∅, fun _ => ends 0 cs, cs, rfl, by simp, by simp,
        by simp, by simp, rfl, hw, hne, ?_⟩
      intro x d hd e he; simpa using hd e he
  | @cons c c₁ c₂ rl rs n m hz hp hrest ih =>
      intro w cs hc hw hne hs
      set SX := spOf cs rl.x
      set SY := spOf cs rl.y
      obtain ⟨cs₁, S0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        lift hp cs SX SY 0 hc hne (fun e he hx => spOf_eq hs he hx) (fun e he hy => spOf_eq hs he hy)
      have hs₁ : SymOK cs₁ := by
        intro e he e' he' hee
        rcases h4 e he with h | ⟨rfl, _⟩ <;> rcases h4 e' he' with h' | ⟨rfl, _⟩
        · exact hs e h e' h' hee
        · exfalso; apply hz; rw [← hc]; exact List.mem_map.mpr ⟨e, h, hee⟩
        · exfalso; apply hz; rw [← hc]; exact List.mem_map.mpr ⟨e', h', hee.symm⟩
        · rfl
      obtain ⟨W', o', S', C', csf, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
        ih w cs₁ h1 (by rw [h2, hw]) h3 hs₁
      refine ⟨fun r => match r with | 0 => SX ++ SY | r + 1 => W' r,
        fun r => match r with | 0 => SX.length | r + 1 => o' r,
        fun r => match r with | 0 => S0 | r + 1 => S' r,
        fun r => match r with | 0 => ends 0 cs | r + 1 => C' r, csf, rfl, ?_, ?_, ?_, ?_,
        g6, g7, g8, ?_⟩
      · intro r hr
        rcases r with _ | r
        · simp only; rw [g1, h8]
        · simp only; exact g2 r (by simpa using hr)
      · intro r hr p hp
        rcases r with _ | r
        · simp only at hp ⊢
          obtain ⟨_, hX, hY, hocc⟩ := h6 p hp
          obtain ⟨hA, hB, hC⟩ := h9 p hp
          have hXl : SX.length ≠ 0 := by simpa using hX
          have hYl : SY.length ≠ 0 := by simpa using hY
          refine ⟨by simp; omega, by omega, by simp; omega, fun i hi => ?_, by simpa using hA, hB, hC⟩
          rw [← hw]; simpa using hocc i hi
        · simp only at hp ⊢
          have := g3 r (by simpa using hr) p hp
          refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, ?_, this.2.2.2.2.2⟩
          rcases this.2.2.2.2.1 with h | h
          · exact Or.inl h
          · exact Or.inr h
      · intro r hr p hp q hq hpq
        rcases r with _ | r
        · exact h7 p hp q hq hpq
        · exact g4 r (by simpa using hr) p hp q hq hpq
      · rw [List.length_cons, Finset.sum_range_succ', g5, ← h5]; simp only; ring
      · intro x d hd e he
        have step : ∀ e ∈ cs₁, ¬ hasRun x e.2 (2 ^ (d + (if S0.Nonempty ∧ (SX ++ SY)[SX.length - 1]? = some x ∧
            (SX ++ SY)[SX.length]? = some x then 1 else 0)) + 1) := by
          intro e he hrun
          rcases h4 e he with h | ⟨rfl, hS, ⟨e1, he1, hx1⟩, ⟨e2, he2, hy2⟩⟩
          · apply hd e h
            refine hrun.mono ?_
            have : 2 ^ d ≤ 2 ^ (d + (if S0.Nonempty ∧ (SX ++ SY)[SX.length - 1]? = some x ∧
                (SX ++ SY)[SX.length]? = some x then 1 else 0)) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have hX : ¬ hasRun x SX (2 ^ d + 1) := by
              have e : e1.2 = SX := spOf_eq hs he1 hx1
              rw [← e]; exact hd e1 he1
            have hY : ¬ hasRun x SY (2 ^ d + 1) := by
              have e : e2.2 = SY := spOf_eq hs he2 hy2
              rw [← e]; exact hd e2 he2
            apply noRun_merge hX hY
            simpa [hS] using hrun
        have := g9 x _ step e he
        rw [List.length_cons, card_filter_range_succ]
        simp only at this ⊢
        convert this using 3
        ring

/-! ### The initial token state and the span data of a run -/

def initToks (w : List β) : List (β × List β) := w.map (fun c => (c, [c]))

theorem initToks_fst (w : List β) : (initToks w).map Prod.fst = w := by
  simp [initToks, Function.comp_def]
theorem initToks_jn : ∀ w : List β, jn (initToks w) = w
  | [] => rfl
  | c :: w => by simp [initToks] at *; exact initToks_jn w

theorem ends_initToks : ∀ (w : List β) (off : ℕ),
    ends off (initToks w) = (Finset.range w.length).image (fun i => off + i + 1)
  | [], off => by simp [initToks]
  | c :: w, off => by
      have ih := ends_initToks w (off + 1)
      simp only [initToks, List.map_cons, ends_cons, List.length_singleton] at ih ⊢
      rw [ih]
      ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, List.length_cons]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨i + 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        rcases i with _ | i
        · left; omega
        · right; exact ⟨i, by omega, by omega⟩

/-- Boundaries of a copy are never junctions of an earlier rule (tokens are created in order). -/
def SpanData.Bdry {w : List β} (sd : SpanData w) : Prop :=
  ∀ r < sd.k, ∀ p ∈ sd.S r, ∀ r' < r, ∀ q ∈ sd.S r', q + sd.o r' ≠ p ∧ q + sd.o r' ≠ p + (sd.W r).length

theorem Run.spanData' {w w' : List β} {rs : List (Rule β)} {u : ℕ} (h : Run w rs w' u) :
    ∃ sd : SpanData w, sd.k = rs.length ∧ sd.util = u ∧ sd.Bdry := by
  obtain ⟨W, o, S, C, csf, g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    run_span h w (initToks w) (initToks_fst w) (initToks_jn w)
      (by simp [initToks]) (by intro e he e' he' hee; simp [initToks] at he he'
                               obtain ⟨a, _, rfl⟩ := he; obtain ⟨b, _, rfl⟩ := he'; simp at hee; simp [hee])
  set k := rs.length
  have anti : ∀ r r', r ≤ r' → r' ≤ k → C r' ⊆ C r := by
    intro r r' hrr' hr'
    induction r' with
    | zero => have : r = 0 := by omega
              subst this; exact le_refl _
    | succ r' ihr =>
        rcases Nat.lt_or_ge r (r' + 1) with h | h
        · rw [g1 r' (by omega)]
          exact (Finset.sdiff_subset).trans (ihr (by omega) (by omega))
        · have : r = r' + 1 := by omega
          subst this; exact le_refl _
  have removed : ∀ r < k, ∀ p ∈ S r, p + o r ∉ C (r + 1) := by
    intro r hr p hp
    rw [g1 r hr, Finset.mem_sdiff]
    intro ⟨_, hn⟩; exact hn (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have juncLT : ∀ r < k, ∀ r' < k, r < r' → ∀ p ∈ S r, ∀ q ∈ S r', p + o r ≠ q + o r' := by
    intro r hr r' hr' hlt p hp q hq he
    apply removed r hr p hp
    rw [he]; exact anti (r + 1) r' (by omega) (by omega) (g2 r' hr' q hq).2.2.2.2.2.1
  have llLT : ∀ r < k, ∀ r' < k, r < r' → (W r).length = 2 → (W r').length = 2 →
      ∀ p ∈ S r, ∀ q ∈ S r', p + 2 ≤ q ∨ q + 2 ≤ p := by
    intro r hr r' hr' hlt hl hl' p hp q hq
    obtain ⟨_, ho1, ho2, _, hA, hB, hC⟩ := g2 r hr p hp
    obtain ⟨_, ho1', ho2', _, hA', hB', hC'⟩ := g2 r' hr' q hq
    have hor : o r = 1 := by omega
    have hor' : o r' = 1 := by omega
    have hrem := removed r hr p hp
    rw [hor] at hrem
    have sub := anti (r + 1) r' (by omega) (by omega)
    rw [hor'] at hB'; rw [hl'] at hC'
    by_contra hcon
    push_neg at hcon
    rcases (show q = p ∨ q = p + 1 ∨ q + 1 = p by omega) with e | e | e
    · subst e; exact hrem (sub hB')
    · subst e
      rcases hA' with h0 | hA'
      · omega
      · exact hrem (sub hA')
    · subst e; exact hrem (sub (by simpa using hC'))
  refine ⟨⟨k, W, o, S, fun r hr p hp => ?_, g3, ?_, ?_, ?_⟩, rfl, g4.symm, ?_⟩
  · obtain ⟨a1, a2, a3, a4, _⟩ := g2 r hr p hp; exact ⟨a1, a2, a3, a4⟩
  · intro r hr r' hr' hne hl hl' p hp q hq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact llLT r hr r' hr' h hl hl' p hp q hq
    · exact (llLT r' hr' r hr h hl' hl q hq p hp).symm
  · intro r hr r' hr' hne p hp q hq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact juncLT r hr r' hr' h p hp q hq
    · exact (juncLT r' hr' r hr h q hq p hp).symm
  · intro x hcnt m hm hx
    by_contra hall
    push_neg at hall
    have notC : ∀ i < 4, m + i ∉ ends 0 csf := by
      intro i hi hmem
      obtain ⟨r, hr, p, hp, he⟩ := hall i hi
      rw [← g5] at hmem
      apply removed r hr p hp
      rw [he]; exact anti (r + 1) k (by omega) le_rfl hmem
    have hlen : m - 1 + 5 ≤ w.length := by
      have := hx 4 (by omega)
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at this; simp at this
    obtain ⟨e, he, j, hj⟩ := interval_in_tok csf 0 (m - 1) 5 (Nat.zero_le _)
      (by rw [g6]; omega) (by omega)
      (by intro v hv ⟨h1, h2⟩; exact notC (v - m) (by omega) (by rw [show m + (v - m) = v by omega]; exact hv))
    have hrun : hasRun x e.2 5 := ⟨j, fun i hi => by rw [hj i hi, g6, Nat.sub_zero]; exact hx i hi⟩
    have hb := g8 x 0 (by
      intro e' he' ⟨j', hj'⟩
      simp [initToks] at he'
      obtain ⟨a, _, rfl⟩ := he'
      have := hj' 1 (by norm_num); simp at this) e he
    apply hb
    refine hrun.mono ?_
    have : 2 ^ (0 + ((Finset.range k).filter (fun r => (S r).Nonempty ∧ (W r)[o r - 1]? = some x ∧
        (W r)[o r]? = some x)).card) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro r hr p hp r' hr' q hq
    dsimp only at hr hp hq ⊢
    obtain ⟨_, _, _, _, hA, _, hC⟩ := g2 r hr p hp
    have ho' := (g2 r' (by omega) q hq).2.1
    have hrem := removed r' (by omega) q hq
    have sub := anti (r' + 1) r (by omega) (by omega)
    refine ⟨fun he => ?_, fun he => hrem (sub (by rw [he]; exact hC))⟩
    rcases hA with h0 | hA
    · omega
    · exact hrem (sub (by rw [he]; exact hA))

theorem Run.spanData {w w' : List β} {rs : List (Rule β)} {u : ℕ} (h : Run w rs w' u) :
    ∃ sd : SpanData w, sd.k = rs.length ∧ sd.util = u := by
  obtain ⟨sd, h1, h2, -⟩ := h.spanData'; exact ⟨sd, h1, h2⟩

/-! ### The span data of a two-type packing -/

def wd (τ : Option β × Option β) : List β := τ.1.toList ++ τ.2.toList

theorem IsPack2.spanData {t : List β} {P : Finset ℕ} (hP : IsPack2 t P) :
    ∃ sd : SpanData t, sd.k = 2 ∧ sd.util = P.card := by
  obtain ⟨hlen, hsep, τ₁, τ₂, hty⟩ := hP
  let ty : ℕ → Option β × Option β := fun i => (t[i]?, t[i+1]?)
  let S : ℕ → Finset ℕ := fun r => match r with
    | 0 => P.filter (fun i => ty i = τ₁)
    | _ => P.filter (fun i => ty i ≠ τ₁)
  let W : ℕ → List β := fun r => match r with | 0 => wd τ₁ | _ => wd τ₂
  have hSP : ∀ r, S r ⊆ P := by
    intro r; rcases r with _ | r <;> exact Finset.filter_subset _ _
  have hty' : ∀ r < 2, ∀ p ∈ S r, ty p = (if r = 0 then τ₁ else τ₂) := by
    intro r hr p hp
    rcases r with _ | r
    · exact (Finset.mem_filter.mp hp).2
    · have h := (Finset.mem_filter.mp hp)
      simp only [show r + 1 ≠ 0 by omega, if_false]
      rcases hty p h.1 with e | e
      · exact absurd e h.2
      · exact e
  have hW : ∀ r < 2, ∀ p ∈ S r, (W r).length = 2 ∧ ∀ i < 2, t[p + i]? = (W r)[i]? := by
    intro r hr p hp
    have hl := hlen p (hSP r hp)
    have e := hty' r hr p hp
    have e' : W r = wd (if r = 0 then τ₁ else τ₂) := by rcases r with _ | r <;> simp [W]
    rw [e', ← e]
    simp only [wd, ty, List.getElem?_eq_getElem (show p < t.length by omega),
      List.getElem?_eq_getElem hl, Option.toList_some]
    refine ⟨rfl, fun i hi => ?_⟩
    rcases i with _ | _ | i
    · simp
    · simp
    · omega
  have hdisj : ∀ p ∈ S 0, p ∉ S 1 := by
    intro p hp hp1; exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp).2
  refine ⟨⟨2, W, fun _ => 1, S, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro r hr p hp
    obtain ⟨e, hocc⟩ := hW r hr p hp
    refine ⟨by simp [e], le_refl _, by simp [e], fun i hi => hocc i (by simp [e] at hi; omega)⟩
  · intro r hr p hp q hq hpq
    obtain ⟨e, _⟩ := hW r hr p hp
    rw [e]; simpa using hsep p (hSP r hp) q (hSP r hq) hpq
  · intro r hr r' hr' hne _ _ p hp q hq
    have hpq : p ≠ q := by
      rintro rfl
      rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;> first | omega | exact hdisj p hp hq | exact hdisj p hq hp
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · left; exact hsep p (hSP r hp) q (hSP r' hq) h
    · right; exact hsep q (hSP r' hq) p (hSP r hp) h
  · intro r hr r' hr' hne p hp q hq he
    have : p = q := by simpa using he
    subst this
    rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;> first | omega | exact hdisj p hp hq | exact hdisj p hq hp
  · intro x _ m hm _
    by_cases h0 : ∃ r < 2, ∃ p ∈ S r, p + 1 = m + 0
    · refine ⟨1, by norm_num, fun r hr p hp he => ?_⟩
      obtain ⟨r0, hr0, p0, hp0, he0⟩ := h0
      have hpp : p = p0 + 1 := by omega
      have := hsep p0 (hSP r0 hp0) p (hSP r hp) (by omega)
      omega
    · push_neg at h0
      exact ⟨0, by norm_num, fun r hr p hp => h0 r hr p hp⟩
  · simp only [SpanData.util, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
    have := Finset.card_filter_add_card_filter_not (s := P) (fun i => ty i = τ₁)
    simpa [S] using this

end BPE
