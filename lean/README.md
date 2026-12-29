# Lean 4 / Mathlib verification of `bpe_recovery.tex`, pages 1–2

This project formally verifies the main theorem of the note: for three merges, greedy BPE achieves at
least 7/12 of the optimal saving, and the bound is attained. It also verifies every result on
pages 1–2 that the main theorem depends on. Everything is proved from first-principles definitions.
There is no `sorry`, `admit`, custom axiom, `native_decide` or external computation.

- Toolchain: Lean `v4.37.1`, Mathlib `v4.37.1` (pinned in `lean-toolchain` and `lakefile.toml`).
- Build: `lake exe cache get && lake build`.
  - `build_clean.log`: a rebuild of all project modules from scratch, ending with the axiom report.
  - `build.log`: the final incremental build.
- Axioms: `lake env lean Axioms.lean`, output in `axioms.log`. Every theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean + Mathlib.

## Files

| file | contents |
|---|---|
| `BpeLean/Defs.lean` | **All definitions that must be trusted.** `PMerge` (partial merge), `Run` (comparator sequence with fresh symbols), `fm` / `cnt` (full left-to-right merge and its count), `GStep` (legal greedy step, arbitrary ties), `OPT`, `IsPack2` / `D`. |
| `BpeLean/Count.lean` | `cnt_spec` (`cnt` = maximum number of non-overlapping replacements); greedy positions `Zs`; the image map `tok` / `img`; `bridge` (surviving cuts with disjoint images of ≤ 2 types ⇒ `≤ D`). |
| `BpeLean/Spans.lean` | Simulation of any run on annotated tokens. This gives `SpanData`: fixed spellings, disjoint copies, distinct junctions, disjoint two-letter replacements across rules, and the "≤ 4 consecutive `x`" property. Also packing ⇒ span data. |
| `BpeLean/Recovery.lean` | The key bound `util ≤ g + (k-1)·D(t)`: case `ab` with a ≠ b (long rules, two-letter rules, the exceptional `ab`/`ba` rules) and case `aa` (run arithmetic). |
| `BpeLean/Main.lean` | Cap, recovery, `D ≤ 2h`, two-merge guarantee, three-merge bound, `OPT` versions, the 27-symbol witness, and `rho3_eq_seven_twelfths`. |
| `BpeLean/Packing.lean` | `D(t) ≤ OPT(t,2)`, assuming `[Infinite β]` (an unlimited supply of fresh symbols). |
| `BpeLean/Tests.lean` | Kernel-checked sanity tests of the semantics, including both rows of the note's witness table. |
| `BpeLean/Audit.lean` | Adversarial audit: no greedy step on the Bool counterexample, freshness-free forms of `D ≤ 2h` and `D ≤ h + D(t₂)`, the strict never-seen freshness model (`strict_main`, `strict_witness`), and the universe-polymorphic `rho3_univ`. |
| `BpeLean/Alt.lean` | Independent formalisation of the rearranged proof (main observation at any position, alternating words, `ab`/`ba` charging, unary `≥4`, the `aa`/`aaa` block bound) and its finish `main_alt` (needs `[Infinite β]` for `D ≤ OPT(t,2)`). It does not use `recovery_span`, `short_step` or the `run5` field. |
| `AltStatements.lean` | Prints the `Alt` statements and axioms (`alt_statements.log`, `alt_build.log`). |
| `Statements.lean` | Prints the full statements with universes and axioms (`statements.log`). |
| `Axioms.lean` | `#print axioms` for the headline theorems. |
| `AUDIT.md` | Faithfulness audit of the definitions, and notes on the proof. |

## Statements (namespace `BPE`)

```lean
theorem cap        : Run w rs w' u → GStep w t g → u ≤ rs.length * g
theorem recovery   : Run w rs w' u → GStep w t g → 1 ≤ rs.length → u ≤ g + (rs.length - 1) * D t
theorem D_le_two_mu: GStep t t' h → D t ≤ 2 * h
theorem D_le_OPT [Infinite β] (t) : D t ≤ OPT t 2
theorem OPT_le_cap      : GStep s t g → OPT s k ≤ k * g
theorem OPT_le_recovery : GStep s t g → 1 ≤ k → OPT s k ≤ g + (k - 1) * D t
theorem OPT_two_merge   : GStep s t g → GStep t t₂ h → 3 * OPT s 2 ≤ 4 * (g + h)
theorem main_theorem    : GStep s t g → GStep t t₂ h → GStep t₂ t₃ j → 7 * OPT s 3 ≤ 12 * (g + h + j)
theorem witness_OPT     : OPT wS 3 = 12          -- wS = ba1bcaabc2aaaabcaa3bcbababa
theorem witness_greedy  : GStep wS wT₁ 4 ∧ GStep wT₁ wT₂ 2 ∧ GStep wT₂ wT₃ 1
theorem rho3_eq_seven_twelfths :
  (∀ (γ : Type) [DecidableEq γ] (s t t₂ t₃ : List γ) (g h j : ℕ),
     GStep s t g → GStep t t₂ h → GStep t₂ t₃ j → 7 * OPT s 3 ≤ 12 * (g + h + j)) ∧
  (∃ s t t₂ t₃ : List ℕ, s.length = 27 ∧ GStep s t 4 ∧ GStep t t₂ 2 ∧ GStep t₂ t₃ 1 ∧
     OPT s 3 = 12 ∧ 7 * OPT s 3 = 12 * (4 + 2 + 1))
```
