import BpeLean.Recovery

/-!
# Main theorems

* `cap`, `OPT_le_cap`          : initial cap, `OPT(s,k) ≤ k·g`.
* `recovery`, `OPT_le_recovery`: key bound, `OPT(s,k) ≤ g + (k-1)·D(t)` for `k ≥ 1`.
* `D_le_two_mu`                : `D(t) ≤ 2h`.
* `two_merge`, `OPT_two_merge` : `3·OPT(s,2) ≤ 4(g+h)` (two-merge guarantee).
* `three_merge`, `main_theorem`: `7·OPT(s,3) ≤ 12(g+h+j)` for every legal greedy run.
* `witness`                    : a 27-symbol string with `OPT = 12` and a legal greedy run `4,2,1`.
* `rho3_eq_seven_twelfths`     : both together.
-/

namespace BPE
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β]

theorem GStep.spec {w w' : List β} {g : ℕ} (h : GStep w w' g) :
    ∃ a b z : β, (∀ x y : β, cnt x y w ≤ cnt a b w) ∧ w' = fm a b z w ∧ g = cnt a b w := by
  obtain ⟨a, b, z, _, h1, h2, h3⟩ := h; exact ⟨a, b, z, h1, h2, h3⟩

/-- **Initial cap.** Every rule of any comparator run gains at most greedy's first gain. -/
theorem cap {w w' t : List β} {rs : List (Rule β)} {u g : ℕ} (hr : Run w rs w' u)
    (hg : GStep w t g) : u ≤ rs.length * g := by
  obtain ⟨a, b, z, hleg, -, rfl⟩ := hg.spec
  obtain ⟨sd, hk, hu⟩ := hr.spanData
  rw [← hu, ← hk, SpanData.util]
  calc ∑ r ∈ Finset.range sd.k, (sd.S r).card ≤ ∑ r ∈ Finset.range sd.k, cnt a b w :=
        Finset.sum_le_sum (fun r hr => cap_step sd a b hleg r (by simpa using hr))
    _ = sd.k * cnt a b w := by simp

/-- **Key bound (recovery).** -/
theorem recovery {w w' t : List β} {rs : List (Rule β)} {u g : ℕ} (hr : Run w rs w' u)
    (hg : GStep w t g) (hk : 1 ≤ rs.length) : u ≤ g + (rs.length - 1) * D t := by
  obtain ⟨a, b, z, hleg, rfl, rfl⟩ := hg.spec
  obtain ⟨sd, hsk, hu⟩ := hr.spanData
  rw [← hu, ← hsk]
  exact recovery_span sd a b z hleg (by omega)

/-- `D(t) ≤ 2h` where `h` is the gain of a legal greedy step on `t`. -/
theorem D_le_two_mu {t t' : List β} {h : ℕ} (hh : GStep t t' h) : D t ≤ 2 * h := by
  obtain ⟨a, b, z, hleg, -, rfl⟩ := hh.spec
  obtain ⟨P, hP, hc⟩ := D_spec t
  rw [← hc]; exact pack_le_two_mu hP hleg

/-- Two further greedy steps recover three quarters of `D(t)`. -/
theorem D_le_steps {t t₂ t₃ : List β} {h j : ℕ} (hh : GStep t t₂ h) (hj : GStep t₂ t₃ j) :
    3 * D t ≤ 4 * (h + j) := by
  have h1 := D_le_two_mu hh
  obtain ⟨a, b, z, hleg, rfl, rfl⟩ := hh.spec
  obtain ⟨P, hP, hc⟩ := D_spec t
  obtain ⟨sd, hk, hu⟩ := hP.spanData
  have h2 := recovery_span sd a b z hleg (by omega)
  rw [hu, hk, hc] at h2
  have h3 := D_le_two_mu hj
  simp at h2
  omega

/-- **Two-merge guarantee.** -/
theorem two_merge {s s' t t₂ : List β} {rs : List (Rule β)} {B g h : ℕ}
    (hg : GStep s t g) (hh : GStep t t₂ h) (hr : Run s rs s' B) (hk : rs.length ≤ 2) :
    3 * B ≤ 4 * (g + h) := by
  have hc := cap hr hg
  have hD := D_le_two_mu hh
  rcases Nat.eq_zero_or_pos rs.length with h0 | hpos
  · rw [h0] at hc; omega
  · have hrec := recovery hr hg hpos
    interval_cases hl : rs.length <;> simp at hrec hc <;> omega

/-- **Three-merge lower bound** for a single comparator run. -/
theorem three_merge {s s' t t₂ t₃ : List β} {rs : List (Rule β)} {u g h j : ℕ}
    (hg : GStep s t g) (hh : GStep t t₂ h) (hj : GStep t₂ t₃ j) (hr : Run s rs s' u)
    (hk : rs.length ≤ 3) : 7 * u ≤ 12 * (g + h + j) := by
  have hc := cap hr hg
  have hD := D_le_steps hh hj
  rcases Nat.eq_zero_or_pos rs.length with h0 | hpos
  · rw [h0] at hc; omega
  · have hrec := recovery hr hg hpos
    interval_cases hl : rs.length <;> simp at hrec hc <;> omega

/-! ### `OPT` -/

theorem OPT_set_bdd (w : List β) (k : ℕ) :
    BddAbove {u | ∃ (rs : List (Rule β)) (w' : List β), rs.length ≤ k ∧ Run w rs w' u} := by
  refine ⟨w.length, fun u ⟨rs, w', _, hr⟩ => ?_⟩
  have := hr.length_eq; omega

theorem le_OPT {w w' : List β} {rs : List (Rule β)} {u k : ℕ} (hr : Run w rs w' u)
    (hk : rs.length ≤ k) : u ≤ OPT w k :=
  le_csSup (OPT_set_bdd w k) ⟨rs, w', hk, hr⟩

theorem OPT_attained (w : List β) (k : ℕ) :
    ∃ (rs : List (Rule β)) (w' : List β), rs.length ≤ k ∧ Run w rs w' (OPT w k) :=
  Nat.sSup_mem (s := {u | ∃ (rs : List (Rule β)) (w' : List β), rs.length ≤ k ∧ Run w rs w' u})
    ⟨0, [], w, by simp, Run.nil w⟩ (OPT_set_bdd w k)

theorem OPT_le_cap {s t : List β} {g k : ℕ} (hg : GStep s t g) : OPT s k ≤ k * g := by
  obtain ⟨rs, s', hk, hr⟩ := OPT_attained s k
  exact (cap hr hg).trans (Nat.mul_le_mul_right _ hk)

theorem OPT_le_recovery {s t : List β} {g k : ℕ} (hg : GStep s t g) (hk : 1 ≤ k) :
    OPT s k ≤ g + (k - 1) * D t := by
  obtain ⟨rs, s', hl, hr⟩ := OPT_attained s k
  rcases Nat.eq_zero_or_pos rs.length with h0 | hpos
  · have := cap hr hg; rw [h0] at this; omega
  · exact (recovery hr hg hpos).trans (by
      have : (rs.length - 1) * D t ≤ (k - 1) * D t := Nat.mul_le_mul_right _ (by omega)
      omega)

theorem OPT_two_merge {s t t₂ : List β} {g h : ℕ} (hg : GStep s t g) (hh : GStep t t₂ h) :
    3 * OPT s 2 ≤ 4 * (g + h) := by
  obtain ⟨rs, s', hk, hr⟩ := OPT_attained s 2
  exact two_merge hg hh hr hk

/-- **Main theorem.** For every string and every legal greedy run with three merges,
`G ≥ (7/12)·OPT(s,3)`. -/
theorem main_theorem {s t t₂ t₃ : List β} {g h j : ℕ}
    (hg : GStep s t g) (hh : GStep t t₂ h) (hj : GStep t₂ t₃ j) :
    7 * OPT s 3 ≤ 12 * (g + h + j) := by
  obtain ⟨rs, s', hk, hr⟩ := OPT_attained s 3
  exact three_merge hg hh hj hr hk

/-! ### The finite witness

`ba1bcaabc2aaaabcaa3bcbababa` with `a = 0`, `b = 1`, `c = 2` and separators `3, 4, 5`. -/

def wS : List ℕ := [1,0,3,1,2,0,0,1,2,4,0,0,0,0,1,2,0,0,5,1,2,1,0,1,0,1,0]
def wT₁ : List ℕ := fm 0 1 6 wS
def wT₂ : List ℕ := fm 2 0 7 wT₁
def wT₃ : List ℕ := fm 1 0 8 wT₂

theorem wS_length : wS.length = 27 := by decide

theorem witness_greedy : GStep wS wT₁ 4 ∧ GStep wT₁ wT₂ 2 ∧ GStep wT₂ wT₃ 1 := by
  refine ⟨⟨0, 1, 6, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩,
    ⟨2, 0, 7, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩,
    ⟨1, 0, 8, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩⟩

theorem witness_run : Run wS [⟨0, 0, 6⟩, ⟨1, 0, 7⟩, ⟨1, 2, 8⟩]
    (fm 1 2 8 (fm 1 0 7 (fm 0 0 6 wS))) 12 := by
  have hr := Run.cons (r := ⟨0, 0, 6⟩) (by decide) (fm_pmerge 0 0 6 wS)
    (Run.cons (r := ⟨1, 0, 7⟩) (by decide) (fm_pmerge 1 0 7 _)
      (Run.cons (r := ⟨1, 2, 8⟩) (by decide) (fm_pmerge 1 2 8 _) (Run.nil _)))
  have e : cnt 0 0 wS + (cnt 1 0 (fm 0 0 6 wS) + (cnt 1 2 (fm 1 0 7 (fm 0 0 6 wS)) + 0)) = 12 := by
    decide
  rw [e] at hr
  exact hr

theorem witness_OPT : OPT wS 3 = 12 := by
  apply le_antisymm
  · have := OPT_le_cap (k := 3) witness_greedy.1; omega
  · exact le_OPT witness_run (by simp)

/-- **ρ₃ = 7/12.** The bound holds for every string over every alphabet and every legal greedy
run, and it is attained by a 27-symbol string. -/
theorem rho3_eq_seven_twelfths :
    (∀ (γ : Type) [DecidableEq γ] (s t t₂ t₃ : List γ) (g h j : ℕ),
      GStep s t g → GStep t t₂ h → GStep t₂ t₃ j → 7 * OPT s 3 ≤ 12 * (g + h + j)) ∧
    (∃ s t t₂ t₃ : List ℕ, s.length = 27 ∧ GStep s t 4 ∧ GStep t t₂ 2 ∧ GStep t₂ t₃ 1 ∧
      OPT s 3 = 12 ∧ 7 * OPT s 3 = 12 * (4 + 2 + 1)) := by
  refine ⟨fun γ _ s t t₂ t₃ g h j hg hh hj => main_theorem hg hh hj, ?_⟩
  exact ⟨wS, wT₁, wT₂, wT₃, wS_length, witness_greedy.1, witness_greedy.2.1, witness_greedy.2.2,
    witness_OPT, by rw [witness_OPT]⟩

end BPE
