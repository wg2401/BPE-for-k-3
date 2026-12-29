import BpeLean.Spans

/-!
# The recovery bound (page 2 of the note)

For span data of `k ≥ 1` rules on `w` and a legal greedy first step `(a, b) → z`:

  `util ≤ cnt a b w + (k - 1) * D (fm a b z w)`.
-/

namespace BPE
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {β : Type*} [DecidableEq β]

/-! ### Arithmetic assembly -/

theorem assemble (k g D : ℕ) (n : ℕ → ℕ) (E : Finset ℕ) (hk : 1 ≤ k) (hE : E ⊆ Finset.range k)
    (h1 : ∀ r < k, n r ≤ g) (h2 : ∀ r < k, r ∉ E → n r ≤ D)
    (h3 : 2 ≤ E.card → ∑ r ∈ E, n r ≤ g + (E.card - 1) * D) :
    ∑ r ∈ Finset.range k, n r ≤ g + (k - 1) * D := by
  by_cases hc : 2 ≤ E.card
  · rw [← Finset.sum_sdiff hE]
    have hrest : ∑ r ∈ Finset.range k \ E, n r ≤ (Finset.range k \ E).card * D := by
      calc _ ≤ ∑ r ∈ Finset.range k \ E, D := Finset.sum_le_sum (fun r hr => by
              simp only [Finset.mem_sdiff, Finset.mem_range] at hr; exact h2 r hr.1 hr.2)
        _ = _ := by simp
    have hcard : (Finset.range k \ E).card = k - E.card := by
      rw [Finset.card_sdiff_of_subset hE]; simp
    have h3' := h3 hc
    have hEk : E.card ≤ k := by simpa using Finset.card_le_card hE
    rw [hcard] at hrest
    have : (k - E.card) * D + (E.card - 1) * D = (k - 1) * D := by
      rw [← add_mul]; congr 1; omega
    omega
  · obtain ⟨e0, he0k, hE0⟩ : ∃ e0, e0 < k ∧ ∀ r ∈ E, r = e0 := by
      rcases E.eq_empty_or_nonempty with h | ⟨e, he⟩
      · exact ⟨0, hk, by simp [h]⟩
      · refine ⟨e, by simpa using hE he, fun r hr => ?_⟩
        by_contra hne
        have : 1 < E.card := Finset.one_lt_card.mpr ⟨r, hr, e, he, hne⟩
        omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr he0k)]
    have hrest : ∑ r ∈ (Finset.range k).erase e0, n r ≤ ((Finset.range k).erase e0).card * D := by
      calc _ ≤ ∑ r ∈ (Finset.range k).erase e0, D := Finset.sum_le_sum (fun r hr => by
              simp only [Finset.mem_erase, Finset.mem_range] at hr
              exact h2 r hr.2 (fun hm => hr.1 (hE0 r hm)))
        _ = _ := by simp
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr he0k), Finset.card_range] at hrest
    have := h1 e0 he0k
    omega

/-! ### A shifted version of the bridge -/

theorem bridge_shift (a b z : β) (w : List β) (S : Finset ℕ) (δ : ℕ) (hδ : 1 ≤ δ)
    (h1 : ∀ p ∈ S, p + δ < w.length ∧ p + δ - 1 ∉ Zs a b w)
    (h2 : ∀ p ∈ S, ∀ q ∈ S, p < q → p + 1 < q ∧ (q = p + 2 → p + δ ∉ Zs a b w))
    (τ₁ τ₂ : Option β × Option β)
    (h3 : ∀ p ∈ S, (img a b z w (p + δ - 1), img a b z w (p + δ)) = τ₁ ∨
      (img a b z w (p + δ - 1), img a b z w (p + δ)) = τ₂) :
    S.card ≤ D (fm a b z w) := by
  rw [← Finset.card_image_of_injective S (add_left_injective δ)]
  refine bridge a b z w _ ?_ ?_ τ₁ τ₂ ?_
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨by omega, (h1 p hp).1, (h1 p hp).2⟩
  · intro m hm m' hm' hlt
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm'
    obtain ⟨hA, hB⟩ := h2 p hp q hq (by omega)
    exact ⟨by omega, fun he => hB (by omega)⟩
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact h3 p hp

/-! ### Case 1: greedy pair `(a, b)` with `a ≠ b` -/

theorem mem_Zs_ne {a b : β} (hab : a ≠ b) (w : List β) (i : ℕ) :
    i ∈ Zs a b w ↔ w[i]? = some a ∧ w[i+1]? = some b := by
  rw [mem_Zs_iff]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rintro ⟨hi, hz⟩
    have := (Zs_occ a b w (i - 1) hz).2
    rw [show i - 1 + 1 = i by omega, h1] at this
    exact hab (Option.some.inj this)

theorem cap_step {w : List β} (sd : SpanData w) (a b : β) (hleg : ∀ x y : β, cnt x y w ≤ cnt a b w)
    (r : ℕ) (hr : r < sd.k) : (sd.S r).card ≤ cnt a b w := by
  rcases (sd.S r).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · simp [he]
  · have h2 := (sd.occ r hr p0 hp0).1
    obtain ⟨u, hu⟩ : ∃ u, (sd.W r)[0]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v, hv⟩ : ∃ v, (sd.W r)[1]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    calc (sd.S r).card ≤ cnt u v w := by
          apply pack_le_cnt
          · intro p hp
            have hocc := (sd.occ r hr p hp).2.2.2
            refine ⟨?_, ?_⟩
            · have := hocc 0 (by omega); rw [hu] at this; simpa using this
            · have := hocc 1 (by omega); rw [hv] at this; simpa using this
          · intro p hp q hq hpq
            have := sd.sep r hr p hp q hq hpq; omega
      _ ≤ cnt a b w := hleg u v

theorem long_step {w : List β} (sd : SpanData w) {a b : β} (hab : a ≠ b) (z : β)
    (r : ℕ) (hr : r < sd.k) (hlong : ∀ p ∈ sd.S r, 3 ≤ (sd.W r).length) :
    (sd.S r).card ≤ D (fm a b z w) := by
  have hocc : ∀ p ∈ sd.S r, w[p]? = (sd.W r)[0]? ∧ w[p+1]? = (sd.W r)[1]? ∧ w[p+2]? = (sd.W r)[2]? ∧
      p + 2 < w.length := by
    intro p hp
    obtain ⟨_, _, _, ho⟩ := sd.occ r hr p hp
    have hl := hlong p hp
    have e0 := ho 0 (by omega); have e1 := ho 1 (by omega); have e2 := ho 2 (by omega)
    have elast := ho ((sd.W r).length - 1) (by omega)
    refine ⟨by simpa using e0, e1, e2, ?_⟩
    by_contra hc
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at elast
    simp at elast
  have hsep : ∀ p ∈ sd.S r, ∀ q ∈ sd.S r, p < q → p + 3 ≤ q := by
    intro p hp q hq hpq; have := sd.sep r hr p hp q hq hpq; have := hlong p hp; omega
  by_cases hδ : (sd.W r)[0]? = some a ∧ (sd.W r)[1]? = some b
  · -- choose the cut between the second and third letters
    refine bridge_shift a b z w _ 2 (by norm_num) ?_ ?_ (some z, some z) (some z, (sd.W r)[2]?) ?_
    · intro p hp
      obtain ⟨h0, h1, h2, hl⟩ := hocc p hp
      refine ⟨hl, ?_⟩
      rw [mem_Zs_ne hab]
      rintro ⟨ha, _⟩
      rw [show p + 2 - 1 = p + 1 by omega, h1, hδ.2] at ha
      exact hab (Option.some.inj ha).symm
    · intro p hp q hq hpq; have := hsep p hp q hq hpq; omega
    · intro p hp
      obtain ⟨h0, h1, h2, hl⟩ := hocc p hp
      have hz : p ∈ Zs a b w := (mem_Zs_ne hab w p).mpr ⟨h0.trans hδ.1, h1.trans hδ.2⟩
      have e1 : img a b z w (p + 2 - 1) = some z := by
        apply img_of_cov; right; exact ⟨by omega, by simpa using hz⟩
      rw [e1]
      rcases img_cases a b z w (p + 2) with e | e
      · left; rw [e]
      · right; rw [e, h2]
  · -- choose the cut between the first and second letters
    let v1 : Option β := if (sd.W r)[1]? = some a ∧ (sd.W r)[2]? = some b then some z else (sd.W r)[1]?
    refine bridge_shift a b z w _ 1 le_rfl ?_ ?_ (some z, v1) ((sd.W r)[0]?, v1) ?_
    · intro p hp
      obtain ⟨h0, h1, h2, hl⟩ := hocc p hp
      refine ⟨by omega, ?_⟩
      rw [mem_Zs_ne hab, Nat.add_sub_cancel, h0, h1]
      exact hδ
    · intro p hp q hq hpq; have := hsep p hp q hq hpq; omega
    · intro p hp
      obtain ⟨h0, h1, h2, hl⟩ := hocc p hp
      have hnp : p ∉ Zs a b w := by rw [mem_Zs_ne hab, h0, h1]; exact hδ
      have e2 : img a b z w (p + 1) = v1 := by
        by_cases hc : (sd.W r)[1]? = some a ∧ (sd.W r)[2]? = some b
        · have : p + 1 ∈ Zs a b w := (mem_Zs_ne hab w (p + 1)).mpr ⟨h1.trans hc.1, h2.trans hc.2⟩
          rw [img_of_cov (Or.inl this)]; simp [v1, hc]
        · have hn : ¬(p + 1 ∈ Zs a b w ∨ (1 ≤ p + 1 ∧ p + 1 - 1 ∈ Zs a b w)) := by
            rintro (h | ⟨_, h⟩)
            · rw [mem_Zs_ne hab, h1, h2] at h; exact hc h
            · exact hnp (by simpa using h)
          rw [img_of_not_cov hn, h1]; simp [v1, hc]
      rw [Nat.add_sub_cancel, e2]
      rcases img_cases a b z w p with e | e
      · left; rw [e]
      · right; rw [e, h0]

theorem short_step {w : List β} (sd : SpanData w) {a b : β} (hab : a ≠ b) (z : β)
    (r : ℕ) (hr : r < sd.k) (hshort : sd.W r ≠ [a, b] ∧ sd.W r ≠ [b, a])
    (hlen : ∀ p ∈ sd.S r, (sd.W r).length = 2) :
    (sd.S r).card ≤ D (fm a b z w) := by
  rcases (sd.S r).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · simp [he]
  obtain ⟨u, v, huv⟩ : ∃ u v, sd.W r = [u, v] := by
    have := hlen p0 hp0
    match h : sd.W r, this with
    | [u, v], _ => exact ⟨u, v, rfl⟩
  have hne1 : ¬(u = a ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hshort.1 huv
  have hne2 : ¬(u = b ∧ v = a) := by rintro ⟨rfl, rfl⟩; exact hshort.2 huv
  have hocc : ∀ p ∈ sd.S r, w[p]? = some u ∧ w[p+1]? = some v := by
    intro p hp
    obtain ⟨_, _, _, ho⟩ := sd.occ r hr p hp
    have e0 := ho 0 (by simp [huv]); have e1 := ho 1 (by simp [huv])
    rw [huv] at e0 e1; simpa using And.intro e0 e1
  have hsep : ∀ p ∈ sd.S r, ∀ q ∈ sd.S r, p < q → p + 2 ≤ q := by
    intro p hp q hq hpq; have := sd.sep r hr p hp q hq hpq; rw [huv] at this; simpa using this
  have hnp : ∀ p ∈ sd.S r, p ∉ Zs a b w := by
    intro p hp hz
    rw [mem_Zs_ne hab, (hocc p hp).1, (hocc p hp).2] at hz
    exact hne1 ⟨Option.some.inj hz.1, Option.some.inj hz.2⟩
  have hlt : ∀ p ∈ sd.S r, p + 1 < w.length := by
    intro p hp; have := (hocc p hp).2
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at this; simp at this
  have imgL : ∀ p ∈ sd.S r, u ≠ b → img a b z w p = some u := by
    intro p hp hub
    rw [img_of_not_cov, (hocc p hp).1]
    rintro (h | ⟨h1, h⟩)
    · exact hnp p hp h
    · have := (Zs_occ a b w (p - 1) h).2
      rw [show p - 1 + 1 = p by omega, (hocc p hp).1] at this
      exact hub (Option.some.inj this)
  have imgR : ∀ p ∈ sd.S r, v ≠ a → img a b z w (p + 1) = some v := by
    intro p hp hva
    rw [img_of_not_cov, (hocc p hp).2]
    rintro (h | ⟨h1, h⟩)
    · have := (Zs_occ a b w (p + 1) h).1
      rw [(hocc p hp).2] at this
      exact hva (Option.some.inj this)
    · exact hnp p hp (by simpa using h)
  have hS1 : ∀ p ∈ sd.S r, p + 1 < w.length ∧ p + 1 - 1 ∉ Zs a b w :=
    fun p hp => ⟨hlt p hp, by simpa using hnp p hp⟩
  have hS2 : ∀ p ∈ sd.S r, ∀ q ∈ sd.S r, p < q → p + 1 < q ∧ (q = p + 2 → p + 1 ∉ Zs a b w) := by
    intro p hp q hq hpq
    refine ⟨by have := hsep p hp q hq hpq; omega, fun he hz => ?_⟩
    subst he
    rw [mem_Zs_ne hab, (hocc p hp).2, (hocc _ hq).1] at hz
    exact hne2 ⟨Option.some.inj hz.2, Option.some.inj hz.1⟩
  by_cases hub : u = b
  · have hva : v ≠ a := fun h => hne2 ⟨hub, h⟩
    refine bridge_shift a b z w _ 1 le_rfl hS1 hS2 (some z, some v) (some u, some v) ?_
    intro p hp
    rw [Nat.add_sub_cancel, imgR p hp hva]
    rcases img_cases a b z w p with e | e
    · left; rw [e]
    · right; rw [e, (hocc p hp).1]
  · refine bridge_shift a b z w _ 1 le_rfl hS1 hS2 (some u, some z) (some u, some v) ?_
    intro p hp
    rw [Nat.add_sub_cancel, imgL p hp hub]
    rcases img_cases a b z w (p + 1) with e | e
    · left; rw [e]
    · right; rw [e, (hocc p hp).2]

/-- The exceptional rules `ab` and `ba` together gain at most `g + D`. -/
theorem exc_steps {w : List β} (sd : SpanData w) {a b : β} (hab : a ≠ b) (z : β)
    (E : Finset ℕ) (hE : E ⊆ Finset.range sd.k)
    (hEw : ∀ r ∈ E, sd.W r = [a, b] ∨ sd.W r = [b, a]) :
    ∑ r ∈ E, (sd.S r).card ≤ cnt a b w + D (fm a b z w) := by
  have hEk : ∀ r ∈ E, r < sd.k := fun r hr => by simpa using hE hr
  have hl2 : ∀ r ∈ E, (sd.W r).length = 2 := by
    intro r hr; rcases hEw r hr with h | h <;> simp [h]
  -- pairwise separation of all exceptional windows
  have hsepU : ∀ r ∈ E, ∀ r' ∈ E, ∀ p ∈ sd.S r, ∀ q ∈ sd.S r', p ≠ q → p + 2 ≤ q ∨ q + 2 ≤ p := by
    intro r hr r' hr' p hp q hq hpq
    by_cases hrr : r = r'
    · subst hrr
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · left; have := sd.sep r (hEk r hr) p hp q hq h; rw [hl2 r hr] at this; exact this
      · right; have := sd.sep r (hEk r hr) q hq p hp h; rw [hl2 r hr] at this; exact this
    · exact sd.ll r (hEk r hr) r' (hEk r' hr') hrr (hl2 r hr) (hl2 r' hr') p hp q hq
  have hdisj : (E : Set ℕ).PairwiseDisjoint sd.S := by
    intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := sd.ll r (hEk r hr) r' (hEk r' hr') hne (hl2 r hr) (hl2 r' hr') p hp p hp'
    omega
  set U := E.biUnion sd.S
  have hU : U.card = ∑ r ∈ E, (sd.S r).card := Finset.card_biUnion hdisj
  have memU : ∀ p ∈ U, ∃ r ∈ E, p ∈ sd.S r := fun p hp => Finset.mem_biUnion.mp hp
  have hpair : ∀ p ∈ U, (w[p]? = some a ∧ w[p+1]? = some b) ∨ (w[p]? = some b ∧ w[p+1]? = some a) := by
    intro p hp
    obtain ⟨r, hr, hpr⟩ := memU p hp
    obtain ⟨_, _, _, ho⟩ := sd.occ r (hEk r hr) p hpr
    have e0 := ho 0 (by rw [hl2 r hr]; norm_num); have e1 := ho 1 (by rw [hl2 r hr]; norm_num)
    rcases hEw r hr with h | h <;> rw [h] at e0 e1
    · left; simpa using And.intro e0 e1
    · right; simpa using And.intro e0 e1
  have hsep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p + 2 ≤ q ∨ q + 2 ≤ p := by
    intro p hp q hq hpq
    obtain ⟨r, hr, hpr⟩ := memU p hp
    obtain ⟨r', hr', hqr⟩ := memU q hq
    exact hsepU r hr r' hr' p hpr q hqr hpq
  set Z := Zs a b w
  set Uab := U.filter (fun p => w[p]? = some a)
  set Ub := U.filter (fun p => ¬ w[p]? = some a)
  set Ucov := Ub.filter (fun p => 1 ≤ p ∧ p - 1 ∈ Z)
  set Uunc := Ub.filter (fun p => ¬(1 ≤ p ∧ p - 1 ∈ Z))
  have c1 : Uab.card + Ub.card = U.card := Finset.card_filter_add_card_filter_not _
  have c2 : Ucov.card + Uunc.card = Ub.card := Finset.card_filter_add_card_filter_not _
  have hb : ∀ p ∈ Ub, w[p]? = some b ∧ w[p+1]? = some a := by
    intro p hp
    obtain ⟨hpU, hna⟩ := Finset.mem_filter.mp hp
    rcases hpair p hpU with h | h
    · exact absurd h.1 hna
    · exact h
  -- charge `ab` windows and covered `ba` windows to greedy replacements
  have k1 : Uab.card + Ucov.card ≤ Z.card := by
    have hd : Disjoint Uab Ucov := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2 (Finset.mem_filter.mp hp).2
    rw [← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card_of_injOn (fun p => if w[p]? = some a then p else p - 1)
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have ha := (Finset.mem_filter.mp hp).2
        simp only [ha, if_true]
        rcases hpair p (Finset.mem_filter.mp hp).1 with h | h
        · exact (mem_Zs_ne hab w p).mpr h
        · rw [ha] at h; exact absurd (Option.some.inj h.1) hab
      · have hp' := Finset.mem_filter.mp hp
        have hna := (Finset.mem_filter.mp hp'.1).2
        simp only [hna, if_false]
        exact hp'.2.2
    · intro p hp q hq he
      simp only at he
      have hpU : p ∈ U := by
        rcases Finset.mem_union.mp hp with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      have hqU : q ∈ U := by
        rcases Finset.mem_union.mp hq with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      by_contra hpq
      have hs := hsep p hpU q hqU hpq
      have hp1 : 1 ≤ p ∨ w[p]? = some a := by
        rcases Finset.mem_union.mp hp with h | h
        · right; exact (Finset.mem_filter.mp h).2
        · left; exact (Finset.mem_filter.mp h).2.1
      have hq1 : 1 ≤ q ∨ w[q]? = some a := by
        rcases Finset.mem_union.mp hq with h | h
        · right; exact (Finset.mem_filter.mp h).2
        · left; exact (Finset.mem_filter.mp h).2.1
      split_ifs at he <;> omega
  -- the uncovered `ba` windows are recovered with images `ba` / `bZ`
  have k2 : Uunc.card ≤ D (fm a b z w) := by
    have hu : ∀ p ∈ Uunc, p ∈ Ub ∧ ¬(1 ≤ p ∧ p - 1 ∈ Z) := fun p hp => Finset.mem_filter.mp hp
    have hnp : ∀ p ∈ Uunc, p ∉ Z := by
      intro p hp hz
      rw [mem_Zs_ne hab, (hb p (hu p hp).1).1] at hz
      exact hab (Option.some.inj hz.1).symm
    refine bridge_shift a b z w _ 1 le_rfl ?_ ?_ (some b, some z) (some b, some a) ?_
    · intro p hp
      refine ⟨?_, by simpa using hnp p hp⟩
      have := (hb p (hu p hp).1).2
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at this; simp at this
    · intro p hp q hq hpq
      have hpU := (Finset.mem_filter.mp (hu p hp).1).1
      have hqU := (Finset.mem_filter.mp (hu q hq).1).1
      have := hsep p hpU q hqU (by omega)
      refine ⟨by omega, fun he hz => ?_⟩
      subst he
      exact (hu _ hq).2 ⟨by omega, by simpa using hz⟩
    · intro p hp
      rw [Nat.add_sub_cancel]
      have e1 : img a b z w p = some b := by
        rw [img_of_not_cov, (hb p (hu p hp).1).1]
        rintro (h | h)
        · exact hnp p hp h
        · exact (hu p hp).2 h
      rw [e1]
      rcases img_cases a b z w (p + 1) with e | e
      · left; rw [e]
      · right; rw [e, (hb p (hu p hp).1).2]
  rw [← hU, ← c1, ← c2, Zs_card] at *
  omega

theorem recovery_ne {w : List β} (sd : SpanData w) {a b : β} (hab : a ≠ b) (z : β)
    (hleg : ∀ x y : β, cnt x y w ≤ cnt a b w) (hk : 1 ≤ sd.k) :
    sd.util ≤ cnt a b w + (sd.k - 1) * D (fm a b z w) := by
  set E := (Finset.range sd.k).filter (fun r => sd.W r = [a, b] ∨ sd.W r = [b, a])
  apply assemble sd.k _ _ _ E hk (Finset.filter_subset _ _) (fun r hr => cap_step sd a b hleg r hr)
  · intro r hr hrE
    have hnot : ¬(sd.W r = [a, b] ∨ sd.W r = [b, a]) := by
      intro h; exact hrE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h⟩)
    by_cases hl : ∀ p ∈ sd.S r, 3 ≤ (sd.W r).length
    · exact long_step sd hab z r hr hl
    · push_neg at hl
      obtain ⟨p0, hp0, hl0⟩ := hl
      have h2 := (sd.occ r hr p0 hp0).1
      exact short_step sd hab z r hr ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        (fun p _ => by omega)
  · intro hE
    have := exc_steps sd hab z E (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
    have : D (fm a b z w) ≤ (E.card - 1) * D (fm a b z w) := by
      calc D (fm a b z w) = 1 * D (fm a b z w) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Case 2: greedy pair `(a, a)` -/

/-- Number of consecutive `a`'s ending at position `i`, minus one (for an `a` at `i`). -/
def pr (a : β) (w : List β) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if w[i]? = some a ∧ w[i+1]? = some a then pr a w i + 1 else 0

theorem pr_succ_of {a : β} {w : List β} {i : ℕ} (h : w[i]? = some a ∧ w[i+1]? = some a) :
    pr a w (i + 1) = pr a w i + 1 := by simp [pr, h]

theorem pr_le (a : β) (w : List β) : ∀ i, pr a w i ≤ i
  | 0 => le_rfl
  | i + 1 => by have := pr_le a w i; simp only [pr]; split_ifs <;> omega

theorem pr_pos {a : β} {w : List β} {i : ℕ} (h : 1 ≤ pr a w (i + 1)) :
    w[i]? = some a ∧ w[i+1]? = some a ∧ pr a w (i + 1) = pr a w i + 1 := by
  simp only [pr] at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨hc.1, hc.2, rfl⟩
  · omega

theorem mem_Zs_aa (a : β) (w : List β) : ∀ i,
    i ∈ Zs a a w ↔ w[i]? = some a ∧ w[i+1]? = some a ∧ pr a w i % 2 = 0
  | 0 => by rw [mem_Zs_iff]; simp [pr]
  | i + 1 => by
      rw [mem_Zs_iff]
      have ih := mem_Zs_aa a w i
      simp only [Nat.add_sub_cancel]
      by_cases hc : w[i]? = some a ∧ w[i+1]? = some a
      · rw [pr_succ_of hc]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          have : ¬(pr a w i % 2 = 0) := fun he => h3 ⟨by omega, ih.mpr ⟨hc.1, hc.2, he⟩⟩
          omega
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun ⟨_, hz⟩ => ?_⟩
          have := (ih.mp hz).2.2; omega
      · have hz : i ∉ Zs a a w := fun hz => hc ⟨(ih.mp hz).1, (ih.mp hz).2.1⟩
        have hp : pr a w (i + 1) = 0 := by simp [pr, hc]
        rw [hp]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, rfl⟩
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, fun ⟨_, h⟩ => hz h⟩

theorem pr_run {a : β} {w : List β} : ∀ (d i : ℕ), d ≤ pr a w i → 1 ≤ d → ∀ j ≤ d, w[i - j]? = some a
  | 0, _, _, h, _, _ => by omega
  | d + 1, i, hd, _, j, hj => by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
        rcases i with _ | i'
        · simp [pr] at hd
        · exact ⟨i', rfl⟩
      obtain ⟨h1, h2, h3⟩ := pr_pos (show 1 ≤ pr a w (i' + 1) by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using h2
      · rcases Nat.eq_zero_or_pos d with rfl | hd0
        · have : j = 1 := by omega
          subst this; simpa using h1
        · have := pr_run (a := a) (w := w) d i' (by omega) hd0 (j - 1) (by omega)
          rwa [show i' - (j - 1) = i' + 1 - j by omega] at this

theorem pr_add {a : β} {w : List β} (i : ℕ) : ∀ L, (∀ t ≤ L, w[i + t]? = some a) →
    pr a w (i + L) = pr a w i + L
  | 0, _ => rfl
  | L + 1, h => by
      have ih := pr_add i L (fun t ht => h t (by omega))
      rw [show i + (L + 1) = (i + L) + 1 by omega, pr_succ_of ⟨h L (by omega), by
        have := h (L + 1) le_rfl; rwa [show i + (L + 1) = i + L + 1 by omega] at this⟩, ih]
      ring

theorem recovery_aa {w : List β} (sd : SpanData w) (a z : β)
    (hleg : ∀ x y : β, cnt x y w ≤ cnt a a w) (hk : 1 ≤ sd.k) :
    sd.util ≤ cnt a a w + (sd.k - 1) * D (fm a a z w) := by
  set Z := Zs a a w
  set D' := D (fm a a z w)
  set N := w.length
  have hcov : ∀ i, (i ∈ Z ∨ (1 ≤ i ∧ i - 1 ∈ Z)) → w[i]? = some a := by
    rintro i (h | ⟨h1, h⟩)
    · exact (Zs_occ a a w i h).1
    · have := (Zs_occ a a w (i - 1) h).2; rwa [show i - 1 + 1 = i by omega] at this
  -- junction pairs
  set E := (Finset.range sd.k).filter (fun r => (sd.S r).Nonempty ∧
      (sd.W r)[sd.o r - 1]? = some a ∧ (sd.W r)[sd.o r]? = some a)
  have hjocc : ∀ r < sd.k, ∀ p ∈ sd.S r, w[p + sd.o r - 1]? = (sd.W r)[sd.o r - 1]? ∧
      w[p + sd.o r]? = (sd.W r)[sd.o r]? ∧ p + sd.o r < N ∧ 1 ≤ p + sd.o r := by
    intro r hr p hp
    obtain ⟨h2, ho1, ho2, ho⟩ := sd.occ r hr p hp
    have e1 := ho (sd.o r - 1) (by omega)
    have e2 := ho (sd.o r) ho2
    refine ⟨by rwa [show p + (sd.o r - 1) = p + sd.o r - 1 by omega] at e1, e2, ?_, by omega⟩
    by_contra hc
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem ho2] at e2
    simp at e2
  -- non-`aa` rules are recoverable
  have nonaa : ∀ r < sd.k, r ∉ E → (sd.S r).card ≤ D' := by
    intro r hr hrE
    rcases (sd.S r).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · simp [he]
    have hnot : ¬((sd.W r)[sd.o r - 1]? = some a ∧ (sd.W r)[sd.o r]? = some a) := by
      intro h; exact hrE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ⟨p0, hp0⟩, h⟩)
    obtain ⟨h2, ho1, ho2, _⟩ := sd.occ r hr p0 hp0
    obtain ⟨u, hu⟩ : ∃ u, (sd.W r)[sd.o r - 1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v, hv⟩ : ∃ v, (sd.W r)[sd.o r]? = some v := ⟨_, List.getElem?_eq_getElem ho2⟩
    rw [hu, hv] at hnot
    have hnuv : ¬(u = a ∧ v = a) := fun ⟨h1, h2⟩ => hnot ⟨by rw [h1], by rw [h2]⟩
    have hj : ∀ p ∈ sd.S r, w[p + sd.o r - 1]? = some u ∧ w[p + sd.o r]? = some v := by
      intro p hp; obtain ⟨e1, e2, _⟩ := hjocc r hr p hp; rw [hu] at e1; rw [hv] at e2; exact ⟨e1, e2⟩
    have hnz : ∀ p ∈ sd.S r, p + sd.o r - 1 ∉ Z := by
      intro p hp hz
      have := (mem_Zs_aa a w _).mp hz
      rw [(hj p hp).1, show p + sd.o r - 1 + 1 = p + sd.o r by have := (hjocc r hr p hp).2.2.2; omega,
        (hj p hp).2] at this
      exact hnuv ⟨Option.some.inj this.1, Option.some.inj this.2.1⟩
    have imgL : ∀ p ∈ sd.S r, u ≠ a → img a a z w (p + sd.o r - 1) = some u := by
      intro p hp hua
      rw [img_of_not_cov, (hj p hp).1]
      intro h
      have := hcov _ h; rw [(hj p hp).1] at this; exact hua (Option.some.inj this)
    have imgR : ∀ p ∈ sd.S r, v ≠ a → img a a z w (p + sd.o r) = some v := by
      intro p hp hva
      rw [img_of_not_cov, (hj p hp).2]
      intro h
      have := hcov _ h; rw [(hj p hp).2] at this; exact hva (Option.some.inj this)
    have ho1' : 1 ≤ sd.o r := ho1
    by_cases hua : u = a
    · have hva : v ≠ a := fun h => hnuv ⟨hua, h⟩
      refine bridge_shift a a z w _ (sd.o r) ho1' ?_ ?_ (some z, some v) (some u, some v) ?_
      · intro p hp; exact ⟨(hjocc r hr p hp).2.2.1, hnz p hp⟩
      · intro p hp q hq hpq
        have hs := sd.sep r hr p hp q hq hpq
        have hl := (sd.occ r hr p hp).1
        refine ⟨by omega, fun he hz => ?_⟩
        have := (mem_Zs_aa a w _).mp hz
        rw [(hj p hp).2] at this
        exact hva (Option.some.inj this.1)
      · intro p hp
        rw [imgR p hp hva]
        rcases img_cases a a z w (p + sd.o r - 1) with e | e
        · left; rw [e]
        · right; rw [e, (hj p hp).1]
    · refine bridge_shift a a z w _ (sd.o r) ho1' ?_ ?_ (some u, some z) (some u, some v) ?_
      · intro p hp; exact ⟨(hjocc r hr p hp).2.2.1, hnz p hp⟩
      · intro p hp q hq hpq
        have hs := sd.sep r hr p hp q hq hpq
        have hl := (sd.occ r hr p hp).1
        refine ⟨by omega, fun he hz => ?_⟩
        -- `q = p + 2` forces `W r` of length 2 and `o r = 1`
        have hl2 : (sd.W r).length = 2 := by omega
        have ho : sd.o r = 1 := by have := (sd.occ r hr p hp).2.2.1; omega
        have := (mem_Zs_aa a w _).mp hz
        have hq1 := (hj q hq).1
        rw [he, ho, show p + 2 + 1 - 1 = p + 1 + 1 by omega] at hq1
        rw [ho] at this
        rw [hq1] at this
        exact hua (Option.some.inj this.2.1)
      · intro p hp
        rw [imgL p hp hua]
        rcases img_cases a a z w (p + sd.o r) with e | e
        · left; rw [e]
        · right; rw [e, (hj p hp).2]
  -- the `aa` cuts and their classification
  set A := (Finset.range N).filter (fun m => 1 ≤ m ∧ w[m - 1]? = some a ∧ w[m]? = some a)
  have memA : ∀ m ∈ A, 1 ≤ m ∧ m < N ∧ w[m - 1]? = some a ∧ w[m]? = some a := by
    intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm; exact ⟨h2.1, by simpa using h1, h2.2⟩
  have prA : ∀ m ∈ A, pr a w m = pr a w (m - 1) + 1 := by
    intro m hm
    obtain ⟨h1, _, h3, h4⟩ := memA m hm
    have := pr_succ_of (a := a) (w := w) (i := m - 1) ⟨h3, by rwa [show m - 1 + 1 = m by omega]⟩
    rwa [show m - 1 + 1 = m by omega] at this
  set A1 := A.filter (fun m => pr a w m % 2 = 1)
  set A2 := A.filter (fun m => pr a w m % 4 = 2)
  set A0 := A.filter (fun m => pr a w m % 4 = 0)
  have cover : A.card ≤ A1.card + A2.card + A0.card := by
    have : A ⊆ A1 ∪ A2 ∪ A0 := by
      intro m hm
      rcases (show pr a w m % 2 = 1 ∨ pr a w m % 4 = 2 ∨ pr a w m % 4 = 0 by omega) with h | h | h
      · simp [Finset.mem_union, Finset.mem_filter, A1, hm, h]
      · simp [Finset.mem_union, Finset.mem_filter, A2, hm, h]
      · simp [Finset.mem_union, Finset.mem_filter, A0, hm, h]
    calc A.card ≤ (A1 ∪ A2 ∪ A0).card := Finset.card_le_card this
      _ ≤ (A1 ∪ A2).card + A0.card := Finset.card_union_le _ _
      _ ≤ A1.card + A2.card + A0.card := by have := Finset.card_union_le A1 A2; omega
  have hA1 : A1.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun m => m - 1)
    · intro m hm
      dsimp only
      obtain ⟨hmA, hodd⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1, _, h3, h4⟩ := memA m hmA
      rw [Finset.mem_coe, mem_Zs_aa]
      refine ⟨h3, by rwa [show m - 1 + 1 = m by omega], ?_⟩
      have := prA m hmA; omega
    · intro m hm m' hm' he
      have := (memA m (Finset.mem_filter.mp hm).1).1
      have := (memA m' (Finset.mem_filter.mp hm').1).1
      simp only at he; omega
  have hA2 : A2.card ≤ D' := by
    refine bridge a a z w A2 ?_ ?_ (some z, some z) (some z, some a) ?_
    · intro m hm
      obtain ⟨hmA, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1, hlt, _, _⟩ := memA m hmA
      refine ⟨h1, hlt, fun hz => ?_⟩
      have := ((mem_Zs_aa a w _).mp hz).2.2
      have := prA m hmA; omega
    · intro m hm m' hm' hlt
      obtain ⟨hmA, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmA', h2'⟩ := Finset.mem_filter.mp hm'
      obtain ⟨_, _, hm3, hm4⟩ := memA m hmA
      obtain ⟨_, _, hm3', hm4'⟩ := memA m' hmA'
      have hne1 : m' ≠ m + 1 := by
        intro he; subst he
        have := prA (m + 1) hmA'; simp at this; omega
      have hne2 : m' ≠ m + 2 := by
        intro he; subst he
        have e1 : pr a w (m + 1) = pr a w m + 1 :=
          pr_succ_of ⟨hm4, by simpa using hm3'⟩
        have e2 := prA (m + 2) hmA'
        simp at e2; omega
      exact ⟨by omega, fun he => absurd he hne2⟩
    · intro m hm
      obtain ⟨hmA, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1, _, _, h4⟩ := memA m hmA
      have e := prA m hmA
      have hm2 : 2 ≤ m := by have := pr_le a w m; omega
      have hpos : 1 ≤ pr a w (m - 2 + 1) := by rw [show m - 2 + 1 = m - 1 by omega]; omega
      obtain ⟨g1, g2, g3⟩ := pr_pos hpos
      have hz : m - 2 ∈ Z := by
        rw [mem_Zs_aa]
        refine ⟨g1, g2, ?_⟩
        rw [show m - 2 + 1 = m - 1 by omega] at g3; omega
      have e1 : img a a z w (m - 1) = some z := img_of_cov (Or.inr ⟨by omega, by
        rwa [show m - 1 - 1 = m - 2 by omega]⟩)
      rw [e1]
      rcases img_cases a a z w m with e | e
      · left; rw [e]
      · right; rw [e, h4]
  have hA0A2 : A0.card ≤ A2.card := by
    apply Finset.card_le_card_of_injOn (fun m => m - 2)
    · intro m hm
      dsimp only
      obtain ⟨hmA, h0⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1, hlt, _, _⟩ := memA m hmA
      have e := prA m hmA
      have h4 : 4 ≤ pr a w m := by omega
      have hrun := pr_run 4 m h4 (by norm_num)
      have hm4 : 4 ≤ m := by have := pr_le a w m; omega
      have hmA2 : m - 2 ∈ A := by
        refine Finset.mem_filter.mpr ⟨by simp; omega, by omega, ?_, ?_⟩
        · have := hrun 3 (by norm_num); rwa [show m - 3 = m - 2 - 1 by omega] at this
        · exact hrun 2 (by norm_num)
      refine Finset.mem_filter.mpr ⟨hmA2, ?_⟩
      have e2 := prA (m - 1) (Finset.mem_filter.mpr ⟨by simp; omega, by omega,
        by have := hrun 2 (by norm_num); rwa [show m - 2 = m - 1 - 1 by omega] at this,
        hrun 1 (by norm_num)⟩)
      have e3 := prA (m - 2) hmA2
      rw [show m - 1 - 1 = m - 2 by omega] at e2
      omega
    · intro m hm m' hm' he
      have := (memA m (Finset.mem_filter.mp hm).1)
      have := (memA m' (Finset.mem_filter.mp hm').1)
      have e := prA m (Finset.mem_filter.mp hm).1
      have e' := prA m' (Finset.mem_filter.mp hm').1
      have h0 := (Finset.mem_filter.mp hm).2
      have h0' := (Finset.mem_filter.mp hm').2
      simp only at he
      have hm2 : 2 ≤ m := by have := pr_le a w m; omega
      have hm2' : 2 ≤ m' := by have := pr_le a w m'; omega
      omega
  -- separation of the `A0` cuts
  have sepA0 : ∀ m ∈ A0, ∀ m' ∈ A0, m < m' → m + 4 ≤ m' := by
    intro m hm m' hm' hlt
    obtain ⟨hmA, h0⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmA', h0'⟩ := Finset.mem_filter.mp hm'
    have e := prA m hmA; have e' := prA m' hmA'
    by_contra hc
    have h4 : 4 ≤ pr a w m' := by omega
    have hrun := pr_run 4 m' h4 (by norm_num)
    have := pr_add (a := a) (w := w) m (m' - m) (fun t ht => by
      have := hrun (m' - (m + t)) (by omega); rwa [show m' - (m' - (m + t)) = m + t by omega] at this)
    rw [show m + (m' - m) = m' by omega] at this
    omega
  -- `aa` junctions
  set J := (Finset.range sd.k).biUnion (fun r => (sd.S r).image (· + sd.o r))
  set Jaa := E.biUnion (fun r => (sd.S r).image (· + sd.o r))
  have hEk : ∀ r ∈ E, r < sd.k := fun r hr => by simpa using (Finset.mem_filter.mp hr).1
  have hJaa : Jaa.card = ∑ r ∈ E, (sd.S r).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro r _; exact Finset.card_image_of_injective _ (add_left_injective _)
    · intro r hr r' hr' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hv'
      exact sd.junc r (hEk r hr) r' (hEk r' hr') hne p hp q hq he.symm
  have JaaA : Jaa ⊆ A.filter (· ∈ J) := by
    intro v hv
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, hra, hrb⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨e1, e2, hlt, h1⟩ := hjocc r (hEk r hr) p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa using hlt, h1, by rw [e1, hra], by rw [e2, hrb]⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨r, by simpa using hEk r hr, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have splitA : (A.filter (· ∈ J)).card + (A.filter (fun v => ¬ v ∈ J)).card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hg : Z.card = cnt a a w := Zs_card a a w
  apply assemble sd.k _ _ _ E hk (Finset.filter_subset _ _) (fun r hr => cap_step sd a a hleg r hr) nonaa
  intro hE2
  rw [← hJaa]
  have hJ1 := Finset.card_le_card JaaA
  by_cases hE3 : E.card ≤ 2
  · -- at most two `aa` rules: windows of five `a`'s contain an unused cut
    have hA0J : A0.card ≤ (A.filter (fun v => ¬ v ∈ J)).card := by
      have pick : ∀ m ∈ A0, ∃ c, m - 3 ≤ c ∧ c ≤ m ∧ c ∈ A.filter (fun v => ¬ v ∈ J) := by
        intro m hm
        obtain ⟨hmA, h0⟩ := Finset.mem_filter.mp hm
        obtain ⟨_, hlt, _, _⟩ := memA m hmA
        have e := prA m hmA
        have h4 : 4 ≤ pr a w m := by omega
        have hrun := pr_run 4 m h4 (by norm_num)
        have hm4 : 4 ≤ m := by have := pr_le a w m; omega
        obtain ⟨i, hi, hall⟩ := sd.run5 a hE3 (m - 3) (by omega) (fun i hi => by
          have := hrun (4 - i) (by omega); rwa [show m - (4 - i) = m - 3 - 1 + i by omega] at this)
        refine ⟨m - 3 + i, by omega, by omega, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨by simp; omega, by omega, ?_, ?_⟩, ?_⟩⟩
        · have := hrun (4 - i) (by omega); rwa [show m - (4 - i) = m - 3 + i - 1 by omega] at this
        · have := hrun (3 - i) (by omega); rwa [show m - (3 - i) = m - 3 + i by omega] at this
        · intro hJ
          obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hJ
          obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hv
          exact hall r (by simpa using hr) p hp he
      classical
      let f : ℕ → ℕ := fun m => if h : m ∈ A0 then Classical.choose (pick m h) else 0
      apply Finset.card_le_card_of_injOn f
      · intro m hm
        simp only [f, dif_pos (Finset.mem_coe.mp hm)]
        exact (Classical.choose_spec (pick m hm)).2.2
      · intro m hm m' hm' he
        simp only [f, dif_pos (Finset.mem_coe.mp hm), dif_pos (Finset.mem_coe.mp hm')] at he
        have s := Classical.choose_spec (pick m hm)
        have s' := Classical.choose_spec (pick m' hm')
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := sepA0 m hm m' hm' h; omega
        · have := sepA0 m' hm' m hm h; omega
    have : E.card - 1 = 1 := by omega
    rw [this, one_mul]
    omega
  · have : 2 * D' ≤ (E.card - 1) * D' := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Recovery bound** for span data. -/
theorem recovery_span {w : List β} (sd : SpanData w) (a b z : β)
    (hleg : ∀ x y : β, cnt x y w ≤ cnt a b w) (hk : 1 ≤ sd.k) :
    sd.util ≤ cnt a b w + (sd.k - 1) * D (fm a b z w) := by
  by_cases hab : a = b
  · subst hab; exact recovery_aa sd a z hleg hk
  · exact recovery_ne sd hab z hleg hk

end BPE
