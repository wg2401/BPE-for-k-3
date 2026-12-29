# Faithfulness audit

Which definitions must a reader trust? Only those in `BpeLean/Defs.lean`, which is about 90 lines.
Everything else is proved, and the Lean kernel checks the proofs, including every `decide`
computation. No `native_decide` is used.

## 1. Definitions versus the intended problem

| Intended notion (note, p. 1) | Formal definition | Verdict |
|---|---|---|
| String over an alphabet | `List β`, `β` any type with decidable equality | General. Distinct separator letters are just more letters. |
| A rule replaces disjoint occurrences of an ordered adjacent pair by a fresh symbol | `PMerge x y z w w' n`: an inductive relation that scans `w` and either keeps a symbol or replaces an adjacent `x y` by `z` | Exact. Any set of non-overlapping occurrences can be chosen, and none can overlap (`Tests.lean`: `aaa` admits only one `aa` replacement). |
| Gain = reduction in length | `n` in `PMerge`; `u` in `Run` | `PMerge.length_eq` and `Run.length_eq` prove `|w'| + n = |w|`. |
| Comparator: any disjoint subset per rule, earlier outputs reusable, up to `k` rules | `Run w rs w' u`: rules applied in order, each partially; `OPT w k = sSup {u | ∃ rs w', rs.length ≤ k ∧ Run w rs w' u}` | Exact. A later rule may use earlier outputs (`Tests.lean`). The supremum is attained (`OPT_attained`). |
| Fresh symbol | `r.z ∉ w` (absent from the *current* string) | Slightly more permissive than "never seen before": a symbol that has disappeared may be reused. This only strengthens the comparator and enlarges the set of legal greedy runs. So the lower bound covers the intended model a fortiori. The witness uses never-seen symbols `6, 7, 8`, and `OPT ≤ 12` there comes from the cap, which holds in the permissive model too. |
| Greedy: maximise the number of replacements, arbitrary ties, replace fully left to right | `GStep w w' g := ∃ a b z, z ∉ w ∧ (∀ x y, cnt x y w ≤ cnt a b w) ∧ w' = fm a b z w ∧ g = cnt a b w` | Exact. `cnt_spec` proves that `cnt` equals the maximum number of non-overlapping occurrences, and that `fm` realises it. Ties: any maximising pair and any fresh symbol (`Tests.lean`: both `01` and `10` are legal on `010`; a non-maximal pair is rejected). |
| `g, h, j`, `G = g + h + j`, `O = OPT(s,3)` | three chained `GStep`s; `OPT s 3` | Exact. |
| `G ≥ 7/12 · O` | `7 * OPT s 3 ≤ 12 * (g + h + j)` in ℕ | Equivalent. The case `O = 0` is included. |
| `D(t)`: max number of disjoint adjacent pairs of `t` using at most two ordered pair types | `IsPack2` (pairs `(i, i+1)`, pairwise `i + 2 ≤ j`, types in `{τ₁, τ₂}`); `D t = Nat.findGreatest …` | Exact. The types are written as pairs of `Option β`. At valid positions both entries are `some`, so this is the same notion. `D_spec` and `le_D` characterise it as the maximum. |
| The 27-symbol witness `ba1bcaabc2aaaabcaa3bcbababa` | `wS` with `a=0, b=1, c=2` and separators `3, 4, 5` | `Tests.lean` reproduces both rows of the note's table symbol for symbol. |

**Degenerate greedy steps.** When no pair occurs (a string of length ≤ 1), `GStep` allows a step
of gain 0. Real BPE would stop instead. Both give gain 0, so the theorem is unaffected.

## 2. Proof route and differences from the note

- **Initial cap.** The note uses the junction of each replacement. The formal proof uses the first two
  letters of the rule's fixed spelling, which are disjoint occurrences of one pair. The argument is
  equivalent and slightly simpler.
- **Key bound, case a ≠ b.**
  - Long rules use the note's "first three letters" choice of cut.
  - Two-letter rules use the note's argument.
  - The exceptional `ab`/`ba` rules use the note's charging argument: every `ab` is charged to its Z, a
    covered `ba` to the Z ending at its `b`, and uncovered `ba`'s to images `ba`/`bZ`.
- **Key bound, case aa.** This is the note's run argument, written with a per-position run counter
  `pr`. Cuts are classified by `pr mod 4`:
  - odd: inside a greedy Z;
  - 2: the ZZ / Za packing;
  - 0: windows of 5 consecutive `a`'s.

  For two aa-rules, the "at most four consecutive `a`'s in a final token" fact is proved by
  simulating the run (`run_span`: the longest `x`-run at most doubles at an `xx` junction).
- **The 7/12 combination.**
  - The note: `M = OPT(t,2) ≥ D(t) ≥ (O − g)/2`, then the two-merge guarantee on `t`.
  - The formal proof: the same inequality, applied directly to an optimal *packing* of `t`. That
    packing is realised as two-rule span data. Then `D(t) ≤ h + D(t₂) ≤ h + 2j` and `D(t) ≤ 2h`.
  - This avoids needing `D(t) ≤ OPT(t,2)`, so the main theorem holds over every alphabet, finite
    or infinite.

## 3. Points the formalisation surfaced

1. **`D(t) ≤ OPT(t,2)` needs fresh symbols to exist.** It is proved as `D_le_OPT` under
   `[Infinite β]`. Over `Bool`, `t = [tt,ff,tt,ff]` has `D t = 2` and `OPT t 2 = 0` (`Tests.lean`).
   In the note's model fresh symbols are always available, so this is an **implicit assumption,
   not an error**. The formal main theorem does not use the inequality (see §5).
2. **No mathematical gap was found in pages 1–2.** Every step formalised as written, up to the
   reorganisation in §2.
3. **Not formalised (optional extensions, as instructed):** pages 3–5. These are the equality-case
   structural theorem, the 22/37 and 16/27 gaps, and the four-letter lemma.

## 4. What the axiom report means

`#print axioms` (see `axioms.log`) lists `propext`, `Classical.choice` and `Quot.sound` for every
headline theorem. These are the standard axioms of Lean's logic as used throughout Mathlib.
`Classical.choice` enters through classical decidability in the definition of `D` (and through Mathlib).
No `sorryAx`, no `Lean.ofReduceBool` (which `native_decide` would introduce), and no user axioms appear.

## 5. Adversarial audit (`BpeLean/Audit.lean`, `Statements.lean`, `statements.log`)

**Finite-alphabet counterexample vs. `D ≤ 2h`, `3D ≤ 4(h+j)`.** Not a contradiction. Those bounds
take a greedy step on `t` as a hypothesis, and a greedy step needs a fresh symbol too. On
`[tt,ff,tt,ff]` over `Bool` no greedy step exists (`no_gstep_of_full`), so the bounds are vacuous
there. Their combinatorial content uses no fresh symbol at all: `D_le_two_max` (`D ≤ 2·max count`)
and `D_le_max_add_D` (`D(t) ≤ cnt + D(fm a b z t)` for *any* `z`). The packing is treated as
abstract two-rule span data, never executed as merges.

**Consequence for the scope claim.** Over a finite `β`, `OPT` is restricted to that alphabet and
greedy may be unable to move, so the finite-`β` instances describe a restricted problem. The
intended problem (unlimited fresh symbols) is the instance `β = ℕ` or any infinite type. The
statement covers it with no extra hypothesis.

**Hidden restrictions in the statements.**
- `recovery` needs `1 ≤ rs.length`, as the note does (`k ≥ 1`). Without it the statement is
  still true, since `0 - 1 = 0` in ℕ, so it is not a real restriction.
- `rho3_eq_seven_twelfths` quantifies over `γ : Type`, which is universe 0. That includes ℕ and
  every concrete alphabet. `main_theorem` and `Audit.rho3_univ` are universe-polymorphic.
- The hypotheses are only the three `GStep`s. They are satisfiable, as the witness shows.
- `OPT` is `sSup` over a set proved bounded and attained (`OPT_set_bdd`, `OPT_attained`). So
  the `sSup ∅ = 0` / unbounded = 0 conventions never apply.

**Tie-breaking and comparator coverage.**
- `GStep` existentially picks *any* `(a, b)` of maximum count and *any* `z` absent from the
  string. `main_theorem` is universally quantified over `GStep` proofs, so it covers every tie
  path.
- `OPT` ranges over every `Run`. That means every sequence of ≤ k rules, any disjoint subset per
  rule, operands that may be earlier outputs, and any fresh output symbol.
- Model choice, the same as the note's: greedy counts *non-overlapping replacements* (`aaa` has
  one `aa`). It does not use overlapping pair frequencies as some implementations do.

**Strict freshness (never-seen symbols).** `SRun` / `SGStep` / `SOPT` keep an explicit history of
every symbol seen so far. Every output must avoid the whole history.
- `SRun.toRun` and `SGStep.toGStep` prove strict runs are formal runs.
- `strict_main` gives `7·SOPT ≤ 12·G` for strict greedy runs.
- `strict_witness`: greedy uses never-seen 6, 7, 8, and `SOPT wS 3 = 12` is attained by a run
  using never-seen 6, 7, 8.

So the theorem and the witness hold in both freshness readings.

**Remaining discrepancies (none affect correctness).**
1. The note's page-1 route uses `D(t) ≤ OPT(t,2)` (implicit fresh supply). The Lean route does not.
2. The cap uses first two letters instead of junction letters. Both arguments are correct.
3. A gain-0 greedy step is allowed on strings of length ≤ 1.
4. The witness attains 7/12 for one particular legal tie path, as the note's "with ties" says.
   It is not claimed for every tie rule, such as first-tied-pair.
5. "Same ratio against a full-merge optimum" is not a separate Lean theorem. It is immediate,
   because `witness_run` is built from full merges (`fm_pmerge`).

## 6. Edits to `bpe_recovery.tex` so the text matches the Lean proof

- **(A) Model.** After "…by a fresh symbol.", add: *"Fresh means never used before. An unlimited
  supply is available. The theorem also holds if fresh only means absent from the current
  string."*
- **(B) Key-bound display.** Replace `D(t)\le\min\{2h,\Opt(t,2)\}.` with
  `D(t)\le 2h,\qquad D(t)\le h+2j.` Replace the next three sentences with: *"Each type
  contributes at most $h$. Page 2 uses only fixed spellings, disjoint copies and their junction
  cuts. So it applies to an optimal packing of $t$ viewed as two rules. With greedy's step on $t$,
  it gives $D(t)\le h+D(t_2)\le h+2j$, where $t_2$ is the string after two steps. (Merging the
  pairs one type at a time also shows $D(t)\le\Opt(t,2)$ when two fresh symbols exist.)"*
- **(C) Three merges.** Replace *"Set $M=\Opt(t,2)$. The key bound gives $M\ge(O-g)/2$. Apply
  the two-merge guarantee to the actual continuation from $t$."* with: *"Set $M=D(t)$. The key
  bound gives $M\ge(O-g)/2$. Adding $D\le2h$ to twice $D\le h+2j$ gives $h+j\ge\tfrac34M$."*
  The display is unchanged.
- **(D) Page 2, first paragraph.** Replace *"For any comparison sequence,"* with *"For any
  comparison sequence, or any family of rules given by fixed spellings with disjoint copies (such
  as a two-type packing of $t$),"*.
- **(E) Optional.** In the initial cap, note that the first two letters of the spelling work
  equally well. No change is needed.

No edit is needed in the case analysis on page 2. Every step formalised as written: the
first-three-letters cut, the two-letter rules, the `ab`/`ba` charging, and the run arithmetic
(the `r = 2` and `r ≥ 3` inequalities, checked for each `L mod 4`).

## 7. The rearranged proof (`BpeLean/Alt.lean`)

Verified, with the same axioms. `recovery_alt` gives `u ≤ g + (k-1)·D(t)` for every `k ≥ 1`. `OPT3_le` gives
`OPT(s,3) ≤ g + 2D(t)`, and `main_alt` gives the 7/12 finish as written.

- **New ingredient.** The `aa`/`aaa` block bound. Formally: no three consecutive cuts are junctions
  of rules spelling at most three letters (`no_three`). This uses one fact added to the
  run simulation: a copy's boundaries are never junctions of earlier rules (`SpanData.Bdry`,
  proved in `Run.spanData'`). The counting charges every junction with `pr ≡ 0 (mod 4)` to a free
  cut just before it. So the junctions number at most `|Zs| + |Q4| ≤ g + D`.
- **Finish.** It uses `D(t) ≤ OPT(t,2)`, which needs fresh symbols (`[Infinite β]`), as in §3.
