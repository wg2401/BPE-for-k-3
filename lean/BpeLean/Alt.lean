import BpeLean.Packing

/-!
# The rearranged proof ("one general observation and four exceptional spellings")

An independent formalisation of the alternative proof of the key bound
`OPT(s,k) ≤ g + (k-1)·D(t)`, followed by its 7/12 finish:

* `obs_step`   : **main observation.** A rule whose spelling contains, at *any* position, an
  adjacent pair `xy ∉ {ab, ba}` gains at most `D(t)`.  (Uniform in `a = b` and `a ≠ b`.)
* Greedy `ab`, `a ≠ b`: the remaining words alternate; those of length `≥ 3` are handled by the
  internal `Z` (`long_step`, the cuts `Z|a` for `aba…` and `b|Z` for `bab…`), and the literal
  rules `ab`, `ba` by the joint charging argument (`exc_steps`).
* Greedy `aa`: unary words of length `≥ 4` give at most `⌊L/4⌋ ≤ d_L` copies per run (`u4_step`);
  the spellings `aa`, `aaa` together make at most `L - ⌈L/3⌉ ≤ ⌊L/2⌋ + d_L` merges per run
  (`block_steps`, via "no three consecutive junction cuts", `no_three`).
* `main_alt`   : the finish exactly as written, `D(t) ≤ OPT(t,2)` plus the two-merge guarantee
  on `t`.  This step needs fresh symbols, hence `[Infinite β]`.
-/

namespace BPE.Alt
open BPE
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {β : Type*} [DecidableEq β]

/-! ### The main observation -/

theorem obs_step {w : List β} (sd : SpanData w) (a b z : β) (r : ℕ) (hr : r < sd.k)
    (i : ℕ) (x y : β) (hi : (sd.W r)[i]? = some x) (hi1 : (sd.W r)[i+1]? = some y)
    (hne1 : ¬(x = a ∧ y = b)) (hne2 : ¬(x = b ∧ y = a)) :
    (sd.S r).card ≤ D (fm a b z w) := by
  have hl : i + 1 < (sd.W r).length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi1; simp at hi1
  have hocc : ∀ p ∈ sd.S r, w[p+i]? = some x ∧ w[p+i+1]? = some y := by
    intro p hp
    obtain ⟨_, _, _, ho⟩ := sd.occ r hr p hp
    refine ⟨?_, ?_⟩
    · rw [ho i (by omega)]; exact hi
    · rw [show p + i + 1 = p + (i + 1) by omega, ho (i + 1) hl]; exact hi1
  have hnz : ∀ p ∈ sd.S r, p + i ∉ Zs a b w := by
    intro p hp hz
    have := Zs_occ a b w _ hz
    rw [(hocc p hp).1, (hocc p hp).2] at this
    exact hne1 ⟨Option.some.inj this.1, Option.some.inj this.2⟩
  have hlt : ∀ p ∈ sd.S r, p + i + 1 < w.length := by
    intro p hp; have := (hocc p hp).2
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at this; simp at this
  have hS1 : ∀ p ∈ sd.S r, p + (i + 1) < w.length ∧ p + (i + 1) - 1 ∉ Zs a b w := by
    intro p hp
    rw [show p + (i + 1) - 1 = p + i by omega]
    exact ⟨by have := hlt p hp; omega, hnz p hp⟩
  have hS2 : ∀ p ∈ sd.S r, ∀ q ∈ sd.S r, p < q →
      p + 1 < q ∧ (q = p + 2 → p + (i + 1) ∉ Zs a b w) := by
    intro p hp q hq hpq
    have hs := sd.sep r hr p hp q hq hpq
    refine ⟨by omega, fun he hz => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    have := Zs_occ a b w _ hz
    have hx : w[q]? = some x := by simpa using (hocc q hq).1
    rw [show p + (0 + 1) = p + 0 + 1 by omega, (hocc p hp).2,
      show p + (0 + 1) + 1 = q by omega, hx] at this
    exact hne2 ⟨Option.some.inj this.2, Option.some.inj this.1⟩
  by_cases hxb : x = b
  · have hya : y ≠ a := fun h => hne2 ⟨hxb, h⟩
    refine bridge_shift a b z w _ (i + 1) (by omega) hS1 hS2 (some z, some y) (some x, some y) ?_
    intro p hp
    have eR : img a b z w (p + (i + 1)) = some y := by
      rw [img_of_not_cov]
      · rw [show p + (i + 1) = p + i + 1 by omega]; exact (hocc p hp).2
      · rintro (h | ⟨_, h⟩)
        · have := (Zs_occ a b w _ h).1
          rw [show p + (i + 1) = p + i + 1 by omega, (hocc p hp).2] at this
          exact hya (Option.some.inj this)
        · exact hnz p hp (by rwa [show p + (i + 1) - 1 = p + i by omega] at h)
    rw [eR, show p + (i + 1) - 1 = p + i by omega]
    rcases img_cases a b z w (p + i) with e | e
    · left; rw [e]
    · right; rw [e, (hocc p hp).1]
  · refine bridge_shift a b z w _ (i + 1) (by omega) hS1 hS2 (some x, some z) (some x, some y) ?_
    intro p hp
    have eL : img a b z w (p + i) = some x := by
      rw [img_of_not_cov]
      · exact (hocc p hp).1
      · rintro (h | ⟨h1, h⟩)
        · exact hnz p hp h
        · have := (Zs_occ a b w _ h).2
          rw [show p + i - 1 + 1 = p + i by omega, (hocc p hp).1] at this
          exact hxb (Option.some.inj this)
    rw [show p + (i + 1) - 1 = p + i by omega, eL]
    rcases img_cases a b z w (p + (i + 1)) with e | e
    · left; rw [e]
    · right; rw [e, show p + (i + 1) = p + i + 1 by omega, (hocc p hp).2]

/-! ### Greedy merges `aa`: the packing `ZZ`, `Za` (cuts with `pr ≡ 2 mod 4`) -/

theorem pr_prev {a : β} {w : List β} {m : ℕ} (h : 1 ≤ pr a w m) :
    1 ≤ m ∧ w[m-1]? = some a ∧ w[m]? = some a ∧ pr a w m = pr a w (m - 1) + 1 := by
  rcases m with _ | i
  · simp [pr] at h
  · obtain ⟨h1, h2, h3⟩ := pr_pos h
    exact ⟨by omega, by simpa using h1, h2, by simpa using h3⟩

/-- Cuts `m` (between `m-1` and `m`) whose pair image is `ZZ` or `Za`, one per four letters. -/
def Q4 (a : β) (w : List β) : Finset ℕ :=
  (Finset.range w.length).filter (fun m => w[m]? = some a ∧ pr a w m % 4 = 2)

theorem Q4_le_D (a z : β) (w : List β) : (Q4 a w).card ≤ D (fm a a z w) := by
  have mem : ∀ m ∈ Q4 a w, m < w.length ∧ w[m]? = some a ∧ pr a w m % 4 = 2 := by
    intro m hm; simpa [Q4] using hm
  refine bridge a a z w (Q4 a w) ?_ ?_ (some z, some z) (some z, some a) ?_
  · intro m hm
    obtain ⟨hlt, ha, hp⟩ := mem m hm
    obtain ⟨h1, _, _, he⟩ := pr_prev (show 1 ≤ pr a w m by omega)
    refine ⟨h1, hlt, fun hz => ?_⟩
    have := ((mem_Zs_aa a w (m - 1)).mp hz).2.2
    omega
  · intro m hm m' hm' hlt
    obtain ⟨_, ha, hp⟩ := mem m hm
    obtain ⟨_, ha', hp'⟩ := mem m' hm'
    suffices m + 4 ≤ m' by omega
    by_contra hc
    obtain ⟨h1, hb1, _, he1⟩ := pr_prev (show 1 ≤ pr a w m' by omega)
    obtain ⟨h2, hb2, _, he2⟩ := pr_prev (show 1 ≤ pr a w (m' - 1) by omega)
    have hadd := pr_add (a := a) (w := w) m (m' - m) (by
      intro t ht
      rcases (show t = 0 ∨ m + t = m' - 1 - 1 ∨ m + t = m' - 1 ∨ m + t = m' by omega)
        with h | h | h | h
      · subst h; simpa using ha
      · rw [h]; exact hb2
      · rw [h]; exact hb1
      · rw [h]; exact ha')
    rw [show m + (m' - m) = m' by omega] at hadd
    omega
  · intro m hm
    obtain ⟨_, ha, hp⟩ := mem m hm
    obtain ⟨h1, hb1, _, he1⟩ := pr_prev (show 1 ≤ pr a w m by omega)
    obtain ⟨h2, hb2, _, he2⟩ := pr_prev (show 1 ≤ pr a w (m - 1) by omega)
    have hz : m - 1 - 1 ∈ Zs a a w := by
      rw [mem_Zs_aa]
      exact ⟨hb2, by rw [show m - 1 - 1 + 1 = m - 1 by omega]; exact hb1, by omega⟩
    rw [img_of_cov (Or.inr ⟨by omega, hz⟩)]
    rcases img_cases a a z w m with e | e
    · left; rw [e]
    · right; rw [e, ha]

/-- Rules spelling at least four `a`'s: one `Q4` cut inside every copy. -/
theorem u4_step {w : List β} (sd : SpanData w) (a : β) (r : ℕ) (hr : r < sd.k)
    (hall : ∀ i < (sd.W r).length, (sd.W r)[i]? = some a) (h4 : 4 ≤ (sd.W r).length) :
    (sd.S r).card ≤ (Q4 a w).card := by
  have hocc : ∀ p ∈ sd.S r, ∀ j < 4, w[p + j]? = some a := fun p hp j hj => by
    rw [(sd.occ r hr p hp).2.2.2 j (by omega)]; exact hall j (by omega)
  refine Finset.card_le_card_of_injOn (fun p => p + (6 - pr a w p % 4) % 4) (fun p hp => ?_)
    (fun p hp q hq he => ?_)
  · have hp' : p ∈ sd.S r := by simpa using hp
    have hpr := pr_add (a := a) (w := w) p ((6 - pr a w p % 4) % 4)
      (fun t ht => hocc p hp' t (by omega))
    have hget := hocc p hp' ((6 - pr a w p % 4) % 4) (by omega)
    simp only [Finset.mem_coe, Q4, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hget, by rw [hpr]; omega⟩
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
  · have hp' : p ∈ sd.S r := by simpa using hp
    have hq' : q ∈ sd.S r := by simpa using hq
    simp only at he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := sd.sep r hr p hp' q hq' h; omega
    · have := sd.sep r hr q hq' p hp' h; omega

/-! ### Greedy merges `aa`: the spellings `aa`, `aaa` -/

/-- Copies of a later rule never have a boundary at a junction of an earlier or the same rule. -/
theorem bd_ne {w : List β} (sd : SpanData w) (hB : sd.Bdry) {r r' : ℕ} (hr : r < sd.k)
    (hrr : r' ≤ r) {p q : ℕ} (hp : p ∈ sd.S r) (hq : q ∈ sd.S r') :
    q + sd.o r' ≠ p ∧ q + sd.o r' ≠ p + (sd.W r).length := by
  rcases Nat.lt_or_ge r' r with h | h
  · exact hB r hr p hp r' h q hq
  · obtain rfl : r' = r := by omega
    obtain ⟨_, ho1, ho2, _⟩ := sd.occ r' hr q hq
    rcases lt_trichotomy p q with h | h | h
    · have := sd.sep r' hr p hp q hq h; omega
    · subst h; omega
    · have := sd.sep r' hr q hq p hp h; omega

/-- No three consecutive cuts are junctions of rules spelling at most three letters. -/
theorem no_three {w : List β} (sd : SpanData w) (hB : sd.Bdry) (E J : Finset ℕ)
    (hE : ∀ r ∈ E, r < sd.k ∧ (sd.W r).length ≤ 3)
    (hJ : ∀ c ∈ J, ∃ r ∈ E, ∃ p ∈ sd.S r, p + sd.o r = c) (c : ℕ) :
    ¬ (c ∈ J ∧ c + 1 ∈ J ∧ c + 2 ∈ J) := by
  rintro ⟨j0, j1, j2⟩
  obtain ⟨r0, hr0, p0, hp0, e0⟩ := hJ _ j0
  obtain ⟨r1, hr1, p1, hp1, e1⟩ := hJ _ j1
  obtain ⟨r2, hr2, p2, hp2, e2⟩ := hJ _ j2
  have key : ∀ r ∈ E, ∀ p ∈ sd.S r, c ≤ p + sd.o r → p + sd.o r ≤ c + 2 →
      r0 ≤ r → r1 ≤ r → r2 ≤ r → False := by
    intro r hrE p hp h1 h2 h0' h1' h2'
    obtain ⟨hrk, hl3⟩ := hE r hrE
    obtain ⟨_, ho1, ho2, _⟩ := sd.occ r hrk p hp
    have b0 := bd_ne sd hB hrk h0' hp hp0
    have b1 := bd_ne sd hB hrk h1' hp hp1
    have b2 := bd_ne sd hB hrk h2' hp hp2
    omega
  rcases le_total r0 r1 with a1 | a1 <;> rcases le_total r1 r2 with a2 | a2 <;>
    rcases le_total r0 r2 with a3 | a3 <;>
    first
    | exact key r0 hr0 p0 hp0 (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact key r1 hr1 p1 hp1 (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact key r2 hr2 p2 hp2 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem short_get {a : β} {W : List β} (h : W = [a, a] ∨ W = [a, a, a]) :
    W.length ≤ 3 ∧ ∀ i < W.length, W[i]? = some a := by
  rcases h with rfl | rfl
  · refine ⟨by simp, fun i hi => ?_⟩
    simp at hi; interval_cases i <;> simp
  · refine ⟨by simp, fun i hi => ?_⟩
    simp at hi; interval_cases i <;> simp

/-- **Blocks.** The rules spelling `aa` or `aaa` together gain at most `g + D(t)`. -/
theorem block_steps {w : List β} (sd : SpanData w) (hB : sd.Bdry) (a z : β) (E : Finset ℕ)
    (hE : E ⊆ Finset.range sd.k) (hEw : ∀ r ∈ E, sd.W r = [a, a] ∨ sd.W r = [a, a, a]) :
    ∑ r ∈ E, (sd.S r).card ≤ cnt a a w + D (fm a a z w) := by
  classical
  have hEk : ∀ r ∈ E, r < sd.k := fun r hr => by simpa using hE hr
  set X := E.sigma sd.S
  set J := X.image (fun x => x.2 + sd.o x.1)
  have hX : ∀ x ∈ X, x.1 ∈ E ∧ x.2 ∈ sd.S x.1 := fun x hx => by simpa [X] using hx
  have hJ : ∀ c ∈ J, ∃ r ∈ E, ∃ p ∈ sd.S r, p + sd.o r = c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x.1, (hX x hx).1, x.2, (hX x hx).2, rfl⟩
  have nt := no_three sd hB E J (fun r hr => ⟨hEk r hr, (short_get (hEw r hr)).1⟩) hJ
  -- each junction lies inside a run of `a`'s
  have hjun : ∀ x ∈ X, 1 ≤ x.2 + sd.o x.1 ∧ x.2 + sd.o x.1 < w.length ∧
      w[x.2 + sd.o x.1 - 1]? = some a ∧ w[x.2 + sd.o x.1]? = some a := by
    intro x hx
    obtain ⟨hr, hp⟩ := hX x hx
    obtain ⟨_, ho1, ho2, ho⟩ := sd.occ x.1 (hEk _ hr) x.2 hp
    have hall := (short_get (hEw _ hr)).2
    have e1 := ho (sd.o x.1 - 1) (by omega)
    have e2 := ho (sd.o x.1) ho2
    rw [hall _ (by omega)] at e1
    rw [hall _ ho2] at e2
    refine ⟨by omega, ?_, by rw [← e1]; congr 1; omega, e2⟩
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at e2; simp at e2
  have hprc : ∀ x ∈ X, pr a w (x.2 + sd.o x.1) = pr a w (x.2 + sd.o x.1 - 1) + 1 := by
    intro x hx
    obtain ⟨h1, _, h3, h4⟩ := hjun x hx
    have := pr_succ_of (a := a) (w := w) (i := x.2 + sd.o x.1 - 1)
      ⟨h3, by rw [show x.2 + sd.o x.1 - 1 + 1 = x.2 + sd.o x.1 by omega]; exact h4⟩
    rwa [show x.2 + sd.o x.1 - 1 + 1 = x.2 + sd.o x.1 by omega] at this
  let F : (Σ _ : ℕ, ℕ) → ℕ := fun x =>
    if pr a w (x.2 + sd.o x.1) % 4 = 0 then
      (if x.2 + sd.o x.1 - 1 ∈ J then x.2 + sd.o x.1 - 2 else x.2 + sd.o x.1 - 1)
    else x.2 + sd.o x.1
  set A := Q4 a w ∪ (Zs a a w).image (· + 1)
  -- the charging map
  have hF : ∀ x ∈ X, (pr a w (x.2 + sd.o x.1) % 4 ≠ 0 ∧ F x = x.2 + sd.o x.1) ∨
      (pr a w (x.2 + sd.o x.1) % 4 = 0 ∧ F x ∉ J ∧
        (F x = x.2 + sd.o x.1 - 1 ∨ F x = x.2 + sd.o x.1 - 2)) := by
    intro x hx
    by_cases h0 : pr a w (x.2 + sd.o x.1) % 4 = 0
    · right
      refine ⟨h0, ?_⟩
      have hcJ : x.2 + sd.o x.1 ∈ J := Finset.mem_image_of_mem _ hx
      have hge : 4 ≤ pr a w (x.2 + sd.o x.1) := by have := hprc x hx; omega
      have hc4 : 4 ≤ x.2 + sd.o x.1 := le_trans hge (pr_le a w _)
      by_cases h1 : x.2 + sd.o x.1 - 1 ∈ J
      · have hF : F x = x.2 + sd.o x.1 - 2 := by simp only [F, h0, h1, if_true]
        refine ⟨?_, Or.inr hF⟩
        rw [hF]; intro h2
        apply nt (x.2 + sd.o x.1 - 2)
        refine ⟨h2, ?_, ?_⟩
        · rwa [show x.2 + sd.o x.1 - 2 + 1 = x.2 + sd.o x.1 - 1 by omega]
        · rwa [show x.2 + sd.o x.1 - 2 + 2 = x.2 + sd.o x.1 by omega]
      · have hF : F x = x.2 + sd.o x.1 - 1 := by simp only [F, h0, h1, if_true, if_false]
        exact ⟨by rw [hF]; exact h1, Or.inl hF⟩
    · left; exact ⟨h0, by simp only [F, h0, if_false]⟩
  have hmaps : ∀ x ∈ X, F x ∈ A := by
    intro x hx
    obtain ⟨h1, hlt, hc1, hc⟩ := hjun x hx
    have he := hprc x hx
    have hFx0 := hF x hx
    set c := x.2 + sd.o x.1 with hcdef
    simp only [A, Finset.mem_union, Finset.mem_image, Q4, Finset.mem_filter, Finset.mem_range]
    rcases hFx0 with ⟨h0, hFx⟩ | ⟨h0, _, hFx | hFx⟩
    · rw [hFx]
      by_cases hodd : pr a w c % 2 = 1
      · right; refine ⟨c - 1, ?_, by omega⟩
        rw [mem_Zs_aa]
        exact ⟨hc1, by rw [show c - 1 + 1 = c by omega]; exact hc, by omega⟩
      · left; exact ⟨hlt, hc, by omega⟩
    · obtain ⟨h2, hb2, _, he2⟩ := pr_prev (show 1 ≤ pr a w (c - 1) by omega)
      rw [hFx]; right; refine ⟨c - 1 - 1, ?_, by omega⟩
      rw [mem_Zs_aa]
      exact ⟨hb2, by rw [show c - 1 - 1 + 1 = c - 1 by omega]; exact hc1, by omega⟩
    · obtain ⟨h2, hb2, _, he2⟩ := pr_prev (show 1 ≤ pr a w (c - 1) by omega)
      rw [hFx]; left
      exact ⟨by omega, by rw [show c - 2 = c - 1 - 1 by omega]; exact hb2, by
        rw [show c - 2 = c - 1 - 1 by omega]; omega⟩
  have hjinj : ∀ x ∈ X, ∀ y ∈ X, x.2 + sd.o x.1 = y.2 + sd.o y.1 → x = y := by
    rintro ⟨r, p⟩ hx ⟨r', q⟩ hy he
    obtain ⟨hr, hp⟩ := hX _ hx
    obtain ⟨hr', hq⟩ := hX _ hy
    simp only at hr hp hr' hq he
    by_cases hrr : r = r'
    · subst hrr
      have : p = q := by omega
      subst this; rfl
    · exact absurd he (sd.junc r (hEk r hr) r' (hEk r' hr') hrr p hp q hq)
  have hinj : Set.InjOn F X := by
    intro x hx y hy he
    simp only [Finset.mem_coe] at hx hy
    have hxJ : x.2 + sd.o x.1 ∈ J := Finset.mem_image_of_mem _ hx
    have hyJ : y.2 + sd.o y.1 ∈ J := Finset.mem_image_of_mem _ hy
    apply hjinj x hx y hy
    rcases hF x hx with ⟨h0, hFx⟩ | ⟨h0, hnJ, hFx⟩ <;>
      rcases hF y hy with ⟨h0', hFy⟩ | ⟨h0', hnJ', hFy⟩
    · rw [← hFx, ← hFy]; exact he
    · exact absurd (he ▸ hFx ▸ hxJ) hnJ'
    · exact absurd (he ▸ hFy ▸ hyJ) hnJ
    · -- both junctions have `pr ≡ 0 (mod 4)`; they are at most one apart, hence equal
      have hclose : x.2 + sd.o x.1 ≤ y.2 + sd.o y.1 + 1 ∧ y.2 + sd.o y.1 ≤ x.2 + sd.o x.1 + 1 := by
        have := hjun x hx; have := hjun y hy; omega
      by_contra hne
      have adj : ∀ u ∈ X, ∀ v ∈ X, v.2 + sd.o v.1 = u.2 + sd.o u.1 + 1 →
          pr a w (v.2 + sd.o v.1) = pr a w (u.2 + sd.o u.1) + 1 := by
        intro u hu v hv huv
        have := hprc v hv
        rw [huv] at this ⊢
        rw [this, Nat.add_sub_cancel]
      rcases (show y.2 + sd.o y.1 = x.2 + sd.o x.1 + 1 ∨ x.2 + sd.o x.1 = y.2 + sd.o y.1 + 1 by
          omega) with h | h
      · have := adj x hx y hy h; omega
      · have := adj y hy x hx h; omega
  calc ∑ r ∈ E, (sd.S r).card = X.card := (Finset.card_sigma _ _).symm
    _ ≤ A.card := Finset.card_le_card_of_injOn F (fun x hx => hmaps x (by simpa using hx)) hinj
    _ ≤ (Q4 a w).card + ((Zs a a w).image (· + 1)).card := Finset.card_union_le _ _
    _ ≤ (Q4 a w).card + (Zs a a w).card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ cnt a a w + D (fm a a z w) := by rw [Zs_card]; have := Q4_le_D a z w; omega

/-! ### Assembly -/

theorem recovery_aa_alt {w : List β} (sd : SpanData w) (hB : sd.Bdry) (a z : β)
    (hleg : ∀ x y : β, cnt x y w ≤ cnt a a w) (hk : 1 ≤ sd.k) :
    sd.util ≤ cnt a a w + (sd.k - 1) * D (fm a a z w) := by
  set E := (Finset.range sd.k).filter (fun r => sd.W r = [a, a] ∨ sd.W r = [a, a, a])
  apply assemble sd.k _ _ _ E hk (Finset.filter_subset _ _) (fun r hr => cap_step sd a a hleg r hr)
  · intro r hr hrE
    rcases (sd.S r).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · simp [he]
    have h2 := (sd.occ r hr p0 hp0).1
    by_cases hall : ∀ i < (sd.W r).length, (sd.W r)[i]? = some a
    · have h4 : 4 ≤ (sd.W r).length := by
        by_contra hc
        apply hrE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩)
        have hl : (sd.W r).length = 2 ∨ (sd.W r).length = 3 := by omega
        rcases hl with hl | hl
        · left; apply List.ext_getElem? ; intro i
          by_cases hi : i < 2
          · rw [hall i (by omega)]; interval_cases i <;> simp
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        · right; apply List.ext_getElem? ; intro i
          by_cases hi : i < 3
          · rw [hall i (by omega)]; interval_cases i <;> simp
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      exact (u4_step sd a r hr hall h4).trans (Q4_le_D a z w)
    · push_neg at hall
      obtain ⟨j, hj, hja⟩ := hall
      -- an adjacent pair containing the letter `≠ a`
      obtain ⟨i, hi1, hji⟩ : ∃ i, i + 1 < (sd.W r).length ∧ (j = i ∨ j = i + 1) := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact ⟨0, by omega, Or.inl h⟩
        · exact ⟨j - 1, by omega, Or.inr (by omega)⟩
      obtain ⟨x, hx⟩ : ∃ x, (sd.W r)[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy⟩ : ∃ y, (sd.W r)[i+1]? = some y := ⟨_, List.getElem?_eq_getElem hi1⟩
      have hne : ¬(x = a ∧ y = a) := by
        rintro ⟨rfl, rfl⟩
        rcases hji with rfl | rfl
        · exact hja hx
        · exact hja hy
      exact obs_step sd a a z r hr i x y hx hy hne hne
  · intro hE
    have := block_steps sd hB a z E (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
    have : D (fm a a z w) ≤ (E.card - 1) * D (fm a a z w) := by
      calc D (fm a a z w) = 1 * D (fm a a z w) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

theorem recovery_ne_alt {w : List β} (sd : SpanData w) {a b : β} (hab : a ≠ b) (z : β)
    (hleg : ∀ x y : β, cnt x y w ≤ cnt a b w) (hk : 1 ≤ sd.k) :
    sd.util ≤ cnt a b w + (sd.k - 1) * D (fm a b z w) := by
  set E := (Finset.range sd.k).filter (fun r => sd.W r = [a, b] ∨ sd.W r = [b, a])
  apply assemble sd.k _ _ _ E hk (Finset.filter_subset _ _) (fun r hr => cap_step sd a b hleg r hr)
  · intro r hr hrE
    rcases (sd.S r).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · simp [he]
    have h2 := (sd.occ r hr p0 hp0).1
    by_cases hpair : ∃ i x y, (sd.W r)[i]? = some x ∧ (sd.W r)[i+1]? = some y ∧
        ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)
    · -- main observation
      obtain ⟨i, x, y, hx, hy, h1, h2⟩ := hpair
      exact obs_step sd a b z r hr i x y hx hy h1 h2
    · -- every adjacent pair is `ab` or `ba`: an alternating word
      push_neg at hpair
      by_cases h3 : 3 ≤ (sd.W r).length
      · exact long_step sd hab z r hr (fun _ _ => h3)
      · exfalso
        obtain ⟨u, v, huv⟩ : ∃ u v, sd.W r = [u, v] := by
          match h : sd.W r, (show (sd.W r).length = 2 by omega) with
          | [u, v], _ => exact ⟨u, v, rfl⟩
        have := hpair 0 u v (by simp [huv]) (by simp [huv])
        apply hrE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩)
        by_cases hu : u = a ∧ v = b
        · left; rw [huv, hu.1, hu.2]
        · obtain ⟨rfl, rfl⟩ := this (fun h1 h2 => hu ⟨h1, h2⟩); right; exact huv
  · intro hE
    have := exc_steps sd hab z E (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
    have : D (fm a b z w) ≤ (E.card - 1) * D (fm a b z w) := by
      calc D (fm a b z w) = 1 * D (fm a b z w) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Key bound, by the rearranged proof.** -/
theorem recovery_alt {w w' t : List β} {rs : List (Rule β)} {u g : ℕ} (hr : Run w rs w' u)
    (hg : GStep w t g) (hk : 1 ≤ rs.length) : u ≤ g + (rs.length - 1) * D t := by
  obtain ⟨a, b, z, hleg, rfl, rfl⟩ := hg.spec
  obtain ⟨sd, hsk, hu, hB⟩ := hr.spanData'
  rw [← hu, ← hsk]
  by_cases hab : a = b
  · subst hab; exact recovery_aa_alt sd hB a z hleg (by omega)
  · exact recovery_ne_alt sd hab z hleg (by omega)

theorem OPT_le_alt {s t : List β} {g k : ℕ} (hg : GStep s t g) (hk : 1 ≤ k) :
    OPT s k ≤ g + (k - 1) * D t := by
  obtain ⟨rs, s', hl, hr⟩ := OPT_attained s k
  rcases Nat.eq_zero_or_pos rs.length with h0 | hpos
  · have := cap hr hg; rw [h0] at this; omega
  · exact (recovery_alt hr hg hpos).trans (by
      have : (rs.length - 1) * D t ≤ (k - 1) * D t := Nat.mul_le_mul_right _ (by omega)
      omega)

/-- The boxed claim: `o₁ + o₂ + o₃ ≤ g + 2·D(t)`. -/
theorem OPT3_le {s t : List β} {g : ℕ} (hg : GStep s t g) : OPT s 3 ≤ g + 2 * D t :=
  OPT_le_alt (k := 3) hg (by norm_num)

/-- Two-merge guarantee from the rearranged key bound. -/
theorem two_merge_alt {s t t₂ : List β} {g h : ℕ} (hg : GStep s t g) (hh : GStep t t₂ h) :
    3 * OPT s 2 ≤ 4 * (g + h) := by
  have h1 := OPT_le_cap (k := 2) hg
  have h2 := OPT_le_alt (k := 2) hg (by norm_num)
  have h3 := D_le_two_mu hh
  omega

/-- **The finish as written**: `D(t) ≤ OPT(t,2)` and the two-merge guarantee on `t`.
Merging the packing needs two fresh symbols, hence `[Infinite β]`. -/
theorem main_alt [Infinite β] {s t t₂ t₃ : List β} {g h j : ℕ}
    (hg : GStep s t g) (hh : GStep t t₂ h) (hj : GStep t₂ t₃ j) :
    7 * OPT s 3 ≤ 12 * (g + h + j) := by
  have h1 := OPT3_le hg
  have h2 := OPT_le_cap (k := 3) hg
  have h3 := D_le_OPT t
  have h4 := two_merge_alt hh hj
  omega

end BPE.Alt
