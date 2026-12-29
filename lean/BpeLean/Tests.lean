import BpeLean.Packing

/-! # Semantic sanity checks of the definitions (all checked by the kernel). -/

namespace BPE.Tests
open BPE

/-- Full merges count non-overlapping occurrences: `aaa` has one `aa`, `aaaa` has two. -/
example : cnt 0 0 [0, 0, 0] = 1 := by decide
example : fm 0 0 9 [0, 0, 0] = [9, 0] := by decide
example : cnt 0 0 [0, 0, 0, 0] = 2 := by decide
example : cnt 0 1 [0, 1, 0, 1, 1] = 2 := by decide

/-- Partial merges may choose any disjoint subset, e.g. only the second occurrence. -/
example : PMerge 0 1 9 [0, 1, 0, 1] [0, 1, 9] 1 := .skip 0 (.skip 1 (.merge .nil))

/-- Overlapping occurrences cannot both be replaced. -/
example : ¬ PMerge 0 0 9 [0, 0, 0] [9, 9] 2 := fun h => by
  have := h.length_eq; simp at this

/-- A later rule may use an earlier output as an operand. -/
example : Run [0, 1, 0, 1] [⟨0, 1, 9⟩, ⟨9, 9, 8⟩] [8] 3 :=
  Run.cons (r := ⟨0, 1, 9⟩) (by decide) (.merge (.merge .nil))
    (Run.cons (r := ⟨9, 9, 8⟩) (by decide) (.merge .nil) (Run.nil _))

/-- Output symbols must be fresh. -/
example (u : ℕ) : ¬ Run [0, 1, 2] [⟨0, 1, 2⟩] [2, 2] u := by
  intro h
  cases h with
  | cons hz _ _ => exact hz (by decide)

/-- Greedy ties are broken arbitrarily: both `01` and `10` are legal first steps on `010`. -/
example : GStep [0, 1, 0] [9, 0] 1 :=
  ⟨0, 1, 9, by decide, legal_of_check _ _ _ (by decide), by decide, by decide⟩
example : GStep [0, 1, 0] [0, 9] 1 :=
  ⟨1, 0, 9, by decide, legal_of_check _ _ _ (by decide), by decide, by decide⟩

/-- A pair of smaller count is not a legal greedy choice. -/
example : ¬ GStep [0, 1, 0, 1, 2, 3] [0, 1, 0, 9, 3] 1 := by
  rintro ⟨a, b, z, _, hleg, he, hg⟩
  have h1 := hleg 0 1
  have h0 : cnt 0 1 [0, 1, 0, 1, 2, 3] = 2 := by decide
  have : cnt a b [0, 1, 0, 1, 2, 3] = 1 := hg.symm
  omega

/-- The witness table of the note: strings after two steps. -/
example : wT₂ = [1, 0, 3, 1, 7, 6, 2, 4, 0, 0, 0, 6, 7, 0, 5, 1, 2, 1, 6, 6, 0] := by decide
example : fm 1 0 7 (fm 0 0 6 wS) = [7, 3, 1, 2, 6, 1, 2, 4, 6, 6, 1, 2, 6, 5, 1, 2, 7, 7, 7] := by
  decide

end BPE.Tests

/-! # Why `D_le_OPT` needs infinitely many symbols (audit point 1). -/

namespace BPE.Tests
open BPE

/-- Over `Bool`, `[tt,ff,tt,ff]` has a two-type packing of size 2 ... -/
example : 2 ≤ D [true, false, true, false] := by
  have : IsPack2 [true, false, true, false] {0, 2} := by
    refine ⟨by decide, by decide, (some true, some false), (some true, some false), by decide⟩
  simpa using le_D this

/-- ... but no fresh symbol exists, so no merge at all is possible and `OPT = 0`. -/
example : OPT [true, false, true, false] 2 = 0 := by
  obtain ⟨rs, w', _, hr⟩ := OPT_attained [true, false, true, false] 2
  generalize OPT [true, false, true, false] 2 = u at hr ⊢
  cases hr with
  | nil => rfl
  | @cons _ _ _ r _ _ _ hz _ _ =>
    exact absurd hz (by cases h : r.z <;> simp)

end BPE.Tests
