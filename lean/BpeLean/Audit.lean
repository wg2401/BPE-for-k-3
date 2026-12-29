import BpeLean.Tests

/-!
# Adversarial audit (does not change any definition in `Defs.lean`)

1. Reconciling the finite-alphabet counterexample with `D ≤ 2h`, `3D ≤ 4(h+j)`:
   those bounds have a greedy step as hypothesis, and on the counterexample *no greedy step exists*
   (greedy needs a fresh symbol too).  Their combinatorial content needs no fresh symbol at all.
2. The *strict* ("never seen before") freshness model, written independently with an explicit
   history of used symbols.  Strict runs are formal runs, strict greedy steps are formal greedy
   steps, so the main theorem transfers; the witness is a strict witness.
3. A universe-polymorphic restatement of `rho3_eq_seven_twelfths`.
-/

namespace BPE.Audit
open BPE
set_option linter.unusedSectionVars false

variable {β : Type*} [DecidableEq β]

/-! ### 1. Reconciliation -/

/-- If every symbol of the alphabet occurs in `w`, no greedy step from `w` exists. -/
theorem no_gstep_of_full {w w' : List β} {g : ℕ} (hfull : ∀ c : β, c ∈ w) : ¬ GStep w w' g := by
  rintro ⟨a, b, z, hz, -⟩; exact hz (hfull z)

/-- On the Bool counterexample (`D = 2`, `OPT(t,2) = 0`), the hypotheses of `D_le_two_mu`
and `D_le_steps` are unsatisfiable, so there is no contradiction. -/
example (t' : List Bool) (h : ℕ) : ¬ GStep [true, false, true, false] t' h :=
  no_gstep_of_full (fun c => by cases c <;> decide)

/-- `D ≤ 2·(max count)` holds with no freshness assumption whatsoever. -/
theorem D_le_two_max (t : List β) (a b : β) (hmax : ∀ x y : β, cnt x y t ≤ cnt a b t) :
    D t ≤ 2 * cnt a b t := by
  obtain ⟨P, hP, hc⟩ := D_spec t
  rw [← hc]; exact pack_le_two_mu hP hmax

/-- `D(t) ≤ cnt + D(fm …)` (the key bound applied to an optimal packing of `t`, viewed as abstract
two-rule span data) holds for *any* output symbol `z`, fresh or not. -/
theorem D_le_max_add_D (t : List β) (a b z : β) (hmax : ∀ x y : β, cnt x y t ≤ cnt a b t) :
    D t ≤ cnt a b t + D (fm a b z t) := by
  obtain ⟨P, hP, hc⟩ := D_spec t
  obtain ⟨sd, hk, hu⟩ := hP.spanData
  have := recovery_span sd a b z hmax (by omega)
  rw [hu, hk, hc] at this
  simpa using this

/-! ### 2. Strict freshness: output symbols never seen before -/

/-- Runs with an explicit history `H` of every symbol seen so far (initially the input string's
symbols); each new output symbol must avoid the whole history. -/
inductive SRun : List β → List β → List (Rule β) → List β → ℕ → Prop
  | nil (H w : List β) : SRun H w [] w 0
  | cons {H w w₁ w₂ : List β} {r : Rule β} {rs : List (Rule β)} {n m : ℕ} :
      r.z ∉ H → PMerge r.x r.y r.z w w₁ n → SRun (r.z :: H) w₁ rs w₂ m →
      SRun H w (r :: rs) w₂ (n + m)

/-- Strict optimum: rules start with history = the input string. -/
noncomputable def SOPT (s : List β) (k : ℕ) : ℕ :=
  sSup {u | ∃ (rs : List (Rule β)) (w' : List β), rs.length ≤ k ∧ SRun s s rs w' u}

/-- A strict greedy step with history `H`, exposing its output symbol `z`. -/
def SGStep (H w w' : List β) (g : ℕ) (z : β) : Prop :=
  ∃ a b : β, z ∉ H ∧ (∀ x y : β, cnt x y w ≤ cnt a b w) ∧ w' = fm a b z w ∧ g = cnt a b w

theorem PMerge.mem {x y z : β} {w w' : List β} {n : ℕ} (h : PMerge x y z w w' n) :
    ∀ c ∈ w', c ∈ w ∨ c = z := by
  induction h with
  | nil => simp
  | skip c _ ih =>
      intro d hd; rcases List.mem_cons.mp hd with rfl | hd
      · simp
      · rcases ih d hd with h | h <;> simp [h]
  | merge _ ih =>
      intro d hd; rcases List.mem_cons.mp hd with rfl | hd
      · simp
      · rcases ih d hd with h | h <;> simp [h]

theorem SRun.toRun {H w w' : List β} {rs : List (Rule β)} {u : ℕ} (h : SRun H w rs w' u) :
    (∀ c ∈ w, c ∈ H) → Run w rs w' u := by
  induction h with
  | nil => intro _; exact Run.nil _
  | @cons H w w₁ w₂ r rs n m hz hm _ ih =>
      intro hsub
      refine Run.cons (fun hw => hz (hsub _ hw)) hm (ih ?_)
      intro c hc
      rcases PMerge.mem hm c hc with h | h
      · exact List.mem_cons_of_mem _ (hsub c h)
      · simp [h]

theorem SOPT_le_OPT (s : List β) (k : ℕ) : SOPT s k ≤ OPT s k := by
  unfold SOPT
  refine csSup_le ⟨0, ?_⟩ ?_
  · exact ⟨[], s, by simp, SRun.nil s s⟩
  rintro u ⟨rs, w', hk, hr⟩
  exact le_OPT (hr.toRun (fun _ h => h)) hk

theorem SGStep.toGStep {H w w' : List β} {g : ℕ} {z : β} (h : SGStep H w w' g z)
    (hsub : ∀ c ∈ w, c ∈ H) : GStep w w' g ∧ ∀ c ∈ w', c ∈ z :: H := by
  obtain ⟨a, b, hz, hmax, rfl, rfl⟩ := h
  refine ⟨⟨a, b, z, fun hw => hz (hsub _ hw), hmax, rfl, rfl⟩, ?_⟩
  intro c hc
  rcases PMerge.mem (fm_pmerge a b z w) c hc with h | h
  · exact List.mem_cons_of_mem _ (hsub c h)
  · simp [h]

/-- **Main theorem in the strict model**: every greedy run whose symbols are never reused,
against the strict optimum. -/
theorem strict_main {s t t₂ t₃ : List β} {g h j : ℕ} {z₁ z₂ z₃ : β}
    (hg : SGStep s s t g z₁) (hh : SGStep (z₁ :: s) t t₂ h z₂)
    (hj : SGStep (z₂ :: z₁ :: s) t₂ t₃ j z₃) : 7 * SOPT s 3 ≤ 12 * (g + h + j) := by
  obtain ⟨g1, s1⟩ := hg.toGStep (fun _ h => h)
  obtain ⟨g2, s2⟩ := hh.toGStep s1
  obtain ⟨g3, -⟩ := hj.toGStep s2
  exact (Nat.mul_le_mul_left 7 (SOPT_le_OPT s 3)).trans (main_theorem g1 g2 g3)

/-- **The witness is strict**: greedy uses never-seen symbols 6, 7, 8 and the optimum 12 is
attained by a run with never-seen symbols 6, 7, 8. -/
theorem strict_witness :
    SGStep wS wS wT₁ 4 6 ∧ SGStep (6 :: wS) wT₁ wT₂ 2 7 ∧ SGStep (7 :: 6 :: wS) wT₂ wT₃ 1 8 ∧
    SOPT wS 3 = 12 := by
  refine ⟨⟨0, 1, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩,
    ⟨2, 0, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩,
    ⟨1, 0, by decide, legal_of_check _ _ _ (by decide), rfl, by decide⟩, ?_⟩
  apply le_antisymm
  · exact (SOPT_le_OPT wS 3).trans witness_OPT.le
  · have hr := SRun.cons (H := wS) (r := ⟨0, 0, 6⟩) (by decide) (fm_pmerge 0 0 6 wS)
      (SRun.cons (r := ⟨1, 0, 7⟩) (by decide) (fm_pmerge 1 0 7 _)
        (SRun.cons (r := ⟨1, 2, 8⟩) (by decide) (fm_pmerge 1 2 8 _) (SRun.nil _ _)))
    have e : cnt 0 0 wS + (cnt 1 0 (fm 0 0 6 wS) + (cnt 1 2 (fm 1 0 7 (fm 0 0 6 wS)) + 0)) = 12 := by
      decide
    rw [e] at hr
    exact le_csSup ⟨wS.length, fun u ⟨rs, w', hk, hr⟩ => by
      have := (hr.toRun (fun _ h => h)).length_eq; omega⟩ ⟨_, _, by simp, hr⟩

/-! ### 3. Universe-polymorphic restatement -/

universe u in
theorem rho3_univ :
    (∀ (γ : Type u) [DecidableEq γ] (s t t₂ t₃ : List γ) (g h j : ℕ),
      GStep s t g → GStep t t₂ h → GStep t₂ t₃ j → 7 * OPT s 3 ≤ 12 * (g + h + j)) ∧
    (∃ s t t₂ t₃ : List ℕ, s.length = 27 ∧ GStep s t 4 ∧ GStep t t₂ 2 ∧ GStep t₂ t₃ 1 ∧
      OPT s 3 = 12) :=
  ⟨fun _ _ _ _ _ _ _ _ _ hg hh hj => main_theorem hg hh hj,
   ⟨wS, wT₁, wT₂, wT₃, wS_length, witness_greedy.1, witness_greedy.2.1, witness_greedy.2.2,
     witness_OPT⟩⟩

end BPE.Audit
