import BpeLean.Main

/-!
# `D(t) ≤ OPT(t, 2)` (needs an unlimited supply of fresh symbols)

A two-type packing is realised by two partial merges: first the pairs of the first type, then
those of the second.  Fresh output symbols must exist, so we assume `Infinite β`.
Over a finite alphabet the inequality can fail (e.g. `β = Bool`, `t = [tt, ff, tt, ff]`:
`D t = 2` but no fresh symbol exists, so `OPT t 2 = 0`); the main theorem does not use it.
-/

namespace BPE
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β]

/-- Marked disjoint pairs satisfying `P`. -/
inductive TPack (P : β → β → Prop) : List β → ℕ → Prop
  | nil : TPack P [] 0
  | skip (c : β) {w : List β} {n : ℕ} : TPack P w n → TPack P (c :: w) n
  | take (x y : β) {w : List β} {n : ℕ} : P x y → TPack P w n → TPack P (x :: y :: w) (n + 1)

theorem tpack_of_finset (P : β → β → Prop) : ∀ (t : List β) (S : Finset ℕ),
    (∀ i ∈ S, ∃ x y, t[i]? = some x ∧ t[i+1]? = some y ∧ P x y) →
    (∀ i ∈ S, ∀ j ∈ S, i < j → i + 2 ≤ j) → TPack P t S.card
  | [], S, h1, _ => by
      rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
      · rw [hS]; exact TPack.nil
      · obtain ⟨x, y, hx, _⟩ := h1 i hi; simp at hx
  | [c], S, h1, _ => by
      rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
      · rw [hS]; exact TPack.skip c TPack.nil
      · obtain ⟨x, y, _, hy, _⟩ := h1 i hi; simp at hy
  | c :: d :: r, S, h1, h2 => by
      by_cases h0 : 0 ∈ S
      · obtain ⟨x, y, hx, hy, hP⟩ := h1 0 h0
        have hc : c = x := by simpa using hx
        have hd : d = y := by simpa using hy
        subst hc hd
        have hge : ∀ i ∈ S.erase 0, 2 ≤ i := by
          intro i hi
          have := h2 0 h0 i (Finset.mem_of_mem_erase hi) (by
            have := Finset.ne_of_mem_erase hi; omega)
          omega
        have ih := tpack_of_finset P r ((S.erase 0).image (· - 2))
          (by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            have := hge i hi
            obtain ⟨x', y', hx', hy', hP'⟩ := h1 i (Finset.mem_of_mem_erase hi)
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
            exact ⟨x', y', by simpa using hx', by simpa using hy', hP'⟩)
          (by
            intro j hj j' hj' hlt
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hj'
            have := hge i hi; have := hge i' hi'
            have := h2 i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi') (by omega)
            omega)
        rw [card_image_sub _ _ hge] at ih
        have hcard := Finset.card_erase_add_one h0
        rw [← hcard]
        exact TPack.take c d hP ih
      · have hge : ∀ i ∈ S, 1 ≤ i := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with h | h
          · subst h; exact absurd hi h0
          · exact h
        have ih := tpack_of_finset P (d :: r) (S.image (· - 1))
          (by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            have := hge i hi
            obtain ⟨x', y', hx', hy', hP'⟩ := h1 i hi
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            exact ⟨x', y', by simpa using hx', by simpa using hy', hP'⟩)
          (by
            intro j hj j' hj' hlt
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hj'
            have := hge i hi; have := hge i' hi'
            have := h2 i hi i' hi' (by omega)
            omega)
        rw [card_image_sub _ _ hge] at ih
        exact TPack.skip c ih
termination_by t => t.length

theorem tpack_two (p₁ p₂ : β × β) (z₁ : β) {w : List β} {n : ℕ}
    (h : TPack (fun x y => (x, y) = p₁ ∨ (x, y) = p₂) w n) :
    ∃ w₁ n₁, PMerge p₁.1 p₁.2 z₁ w w₁ n₁ ∧
      ∀ z₂ : β, ∃ w₂ n₂, PMerge p₂.1 p₂.2 z₂ w₁ w₂ n₂ ∧ n₁ + n₂ = n := by
  induction h with
  | nil => exact ⟨[], 0, PMerge.nil, fun z₂ => ⟨[], 0, PMerge.nil, rfl⟩⟩
  | skip c _ ih =>
      obtain ⟨w₁, n₁, h1, h2⟩ := ih
      refine ⟨c :: w₁, n₁, PMerge.skip c h1, fun z₂ => ?_⟩
      obtain ⟨w₂, n₂, h2', he⟩ := h2 z₂
      exact ⟨c :: w₂, n₂, PMerge.skip c h2', he⟩
  | take x y hP _ ih =>
      obtain ⟨w₁, n₁, h1, h2⟩ := ih
      by_cases hp : (x, y) = p₁
      · obtain ⟨rfl, rfl⟩ : x = p₁.1 ∧ y = p₁.2 := by rw [← hp]; simp
        refine ⟨z₁ :: w₁, n₁ + 1, PMerge.merge h1, fun z₂ => ?_⟩
        obtain ⟨w₂, n₂, h2', he⟩ := h2 z₂
        exact ⟨z₁ :: w₂, n₂, PMerge.skip z₁ h2', by omega⟩
      · have hp2 : (x, y) = p₂ := hP.resolve_left hp
        obtain ⟨rfl, rfl⟩ : x = p₂.1 ∧ y = p₂.2 := by rw [← hp2]; simp
        refine ⟨p₂.1 :: p₂.2 :: w₁, n₁, PMerge.skip _ (PMerge.skip _ h1), fun z₂ => ?_⟩
        obtain ⟨w₂, n₂, h2', he⟩ := h2 z₂
        exact ⟨z₂ :: w₂, n₂ + 1, PMerge.merge h2', by omega⟩

/-- **`D(t) ≤ OPT(t, 2)`**, assuming an unlimited supply of fresh symbols. -/
theorem D_le_OPT [Infinite β] (t : List β) : D t ≤ OPT t 2 := by
  obtain ⟨P, ⟨hlen, hsep, τ₁, τ₂, hty⟩, hc⟩ := D_spec t
  obtain ⟨f, -⟩ := Infinite.exists_notMem_finset t.toFinset
  let pr : Option β × Option β → β × β := fun τ => match τ with
    | (some u, some v) => (u, v)
    | _ => (f, f)
  have hpr : ∀ i ∈ P, ∃ x y, t[i]? = some x ∧ t[i+1]? = some y ∧
      ((x, y) = pr τ₁ ∨ (x, y) = pr τ₂) := by
    intro i hi
    have hl := hlen i hi
    refine ⟨t[i], t[i+1], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hl, ?_⟩
    rcases hty i hi with h | h
    · left; rw [← h, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hl]
    · right; rw [← h, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hl]
  have htp := tpack_of_finset (fun x y => (x, y) = pr τ₁ ∨ (x, y) = pr τ₂) t P hpr hsep
  obtain ⟨z₁, hz₁⟩ := Infinite.exists_notMem_finset t.toFinset
  obtain ⟨w₁, n₁, h1, h2⟩ := tpack_two (pr τ₁) (pr τ₂) z₁ htp
  obtain ⟨z₂, hz₂⟩ := Infinite.exists_notMem_finset w₁.toFinset
  obtain ⟨w₂, n₂, h2', he⟩ := h2 z₂
  have hrun : Run t [⟨(pr τ₁).1, (pr τ₁).2, z₁⟩, ⟨(pr τ₂).1, (pr τ₂).2, z₂⟩] w₂ (n₁ + (n₂ + 0)) :=
    Run.cons (by simpa using hz₁) h1 (Run.cons (by simpa using hz₂) h2' (Run.nil w₂))
  rw [← hc, ← he]
  have := le_OPT hrun (k := 2) (by simp)
  simpa using this

end BPE
