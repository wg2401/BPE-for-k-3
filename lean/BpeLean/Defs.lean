import Mathlib

/-!
# Byte-pair encoding: semantics from first principles

* Strings are `List β` over an arbitrary alphabet `β` with decidable equality.
* `PMerge x y z w w' n` : a *partial merge* of the ordered pair `(x, y)` into the symbol `z`:
  any set of non-overlapping adjacent occurrences of `x y` in `w` is replaced by `z`,
  giving `w'`; `n` is the number of replacements (= the saving `w.length - w'.length`).
* `Run w rs w' u` : the comparator applies the rules `rs` in order, each *partially*; every
  output symbol must be *fresh* (absent from the current string).  Later rules may use earlier
  outputs as operands.  `u` is the total saving.
* `fm a b z w` : the full left-to-right merge used by greedy BPE; `cnt a b w` its number of
  replacements, which is the maximum number of non-overlapping occurrences (`cnt_spec`).
* `GStep w w' g` : one legal greedy step: a pair of maximum count, ties broken arbitrarily,
  a fresh output symbol, full left-to-right replacement; `g` is its saving.
* `OPT w k` : best total saving of at most `k` partial merges.
* `D t` : maximum number of pairwise disjoint adjacent pairs of `t` using at most two
  ordered pair types.
-/

namespace BPE

variable {β : Type*} [DecidableEq β]

/-- Partial merge of the pair `(x, y)` into `z`, making `n` replacements. -/
inductive PMerge (x y z : β) : List β → List β → ℕ → Prop
  | nil : PMerge x y z [] [] 0
  | skip (c : β) {w w' : List β} {n : ℕ} :
      PMerge x y z w w' n → PMerge x y z (c :: w) (c :: w') n
  | merge {w w' : List β} {n : ℕ} :
      PMerge x y z w w' n → PMerge x y z (x :: y :: w) (z :: w') (n + 1)

/-- A merge rule `(x, y) → z`. -/
structure Rule (β : Type*) where
  x : β
  y : β
  z : β

/-- A comparator run: the rules are applied in order, each partially, each with a fresh
output symbol.  `u` is the total number of replacements (total saving). -/
inductive Run : List β → List (Rule β) → List β → ℕ → Prop
  | nil (w : List β) : Run w [] w 0
  | cons {w w₁ w₂ : List β} {r : Rule β} {rs : List (Rule β)} {n m : ℕ} :
      r.z ∉ w → PMerge r.x r.y r.z w w₁ n → Run w₁ rs w₂ m → Run w (r :: rs) w₂ (n + m)

/-- Full left-to-right merge of `(a, b)` into `z`. -/
def fm (a b z : β) : List β → List β
  | x :: y :: r => if x = a ∧ y = b then z :: fm a b z r else x :: fm a b z (y :: r)
  | l => l

/-- Number of replacements made by the full left-to-right merge of `(a, b)`. -/
def cnt (a b : β) : List β → ℕ
  | x :: y :: r => if x = a ∧ y = b then cnt a b r + 1 else cnt a b (y :: r)
  | _ => 0

/-- One legal greedy step from `w` to `w'` with saving `g`: some pair of maximum count
(arbitrary tie-breaking), a fresh output symbol, full left-to-right replacement. -/
def GStep (w w' : List β) (g : ℕ) : Prop :=
  ∃ a b z : β, z ∉ w ∧ (∀ x y : β, cnt x y w ≤ cnt a b w) ∧ w' = fm a b z w ∧ g = cnt a b w

/-- Best saving of at most `k` partial merges. -/
noncomputable def OPT (w : List β) (k : ℕ) : ℕ :=
  sSup {u | ∃ (rs : List (Rule β)) (w' : List β), rs.length ≤ k ∧ Run w rs w' u}

/-- `P` is a set of pairwise disjoint adjacent pairs `(i, i+1)` of `t` of at most two ordered
types. -/
def IsPack2 (t : List β) (P : Finset ℕ) : Prop :=
  (∀ i ∈ P, i + 1 < t.length) ∧ (∀ i ∈ P, ∀ j ∈ P, i < j → i + 2 ≤ j) ∧
  ∃ τ₁ τ₂ : Option β × Option β, ∀ i ∈ P, (t[i]?, t[i+1]?) = τ₁ ∨ (t[i]?, t[i+1]?) = τ₂

open Classical in
/-- `D t`: the largest such packing. -/
noncomputable def D (t : List β) : ℕ :=
  Nat.findGreatest (fun n => ∃ P, IsPack2 t P ∧ P.card = n) t.length

end BPE
