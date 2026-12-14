module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function
public import Mathlib.Data.ZMod.Basic

/-!
# Shared Public Definitions for `Challenge` and `Solution`

Byte-identical mirror of the public definitions in `Challenge.lean`, built
purely over Mathlib primitives.
-/

set_option autoImplicit false

@[expose] public section

namespace AffineCapSetBounds

/-- The `d`-dimensional ternary affine space `AG(d, 3) = (ZMod 3)^d`. -/
abbrev TernarySpace (d : ℕ) := Fin d → ZMod 3

/-- A finite subset `S ⊆ AG(d, 3)` is a cap set if every zero-sum triple in `S` is constant. -/
def IsCapSet {d : ℕ} (S : Finset (TernarySpace d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y ∧ y = z

/-- Existence of a cap set of cardinality `s` in `AG(n, 3)`. -/
def HasCap (n s : ℕ) : Prop :=
  ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = s

/-- Homogeneous representatives of a projective cap in `PG(d - 1, 3)`: nonzero vectors with no
opposite pair and no three distinct elements lying on a projective line. -/
structure IsProjectiveCap {d : ℕ} (R : Finset (TernarySpace d)) : Prop where
  nonzero : (0 : TernarySpace d) ∉ R
  no_opposites : ∀ x ∈ R, -x ∉ R
  no_line : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a b c : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a • x + b • y + c • z = 0 → x = y ∧ y = z

/-- Standard bilinear dot product on `AG(6, 3)`. -/
def dot6 (u x : TernarySpace 6) : ZMod 3 :=
  ∑ i : Fin 6, u i * x i

/-- The ten weight-`3` blocks of Hill's `2-(6, 3, 2)` design on `Fin 6`. -/
def hillSupports : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
   {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}

/-- Hill's `112`-point cap in `AG(6, 3)`: the `80` vectors supported on the ten blocks of
`hillSupports` together with the `32` full-support vectors whose coordinate product is `1` in
`ZMod 3`. -/
def hillCap : Finset (TernarySpace 6) :=
  Finset.univ.filter fun x =>
    (Finset.univ.filter fun i : Fin 6 => x i ≠ 0) ∈ hillSupports ∨
    ∏ i : Fin 6, x i = 1

/-- Linear recurrence tracking `(cap size, distinguished hyperplane section size)` under iterated
substitution by the 7-dimensional Calderbank–Fishburn pairwise-cap triple. -/
def recurrenceSizes (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | k + 1 =>
    let p := recurrenceSizes a b k
    (64 * p.1 + 108 * p.2, 32 * p.1 + 48 * p.2)

/-- Simultaneous-substitution cap size at dimension `21 + r + 6 * k` (`0 ≤ r < 6`). -/
def simultaneousTerm (r k : ℕ) : ℕ :=
  match r with
  | 0 => (recurrenceSizes 32579584 15171584 k).2
  | 1 => (recurrenceSizes 628736 294400 (k + 1)).2
  | 2 => (recurrenceSizes 12160 5744 (k + 2)).2
  | 3 => (recurrenceSizes 236 112 (k + 3)).2
  | 4 => (recurrenceSizes 236 112 (k + 3)).1
  | _ => (recurrenceSizes 1104 512 (k + 3)).2

/-- Verified simultaneous-substitution cap size in dimension `n ≥ 21` (`0` for `n < 21`). -/
def simultaneousBound (n : ℕ) : ℕ :=
  if n < 21 then 0 else simultaneousTerm ((n - 21) % 6) ((n - 21) / 6)

/-- Reference table of affine ternary cap sizes for dimensions `1` through `22` (index `i`
corresponds to dimension `i.val + 1`), combining the exact values for `d = 1..5` with the
verified constructions for `d = 6..22` in this repository. -/
def secantTable (i : Fin 22) : ℕ :=
  [2, 4, 9, 20, 45, 112, 236, 512, 1104, 2432, 5744, 13048, 27776, 60704, 129792,
   296192, 671552, 1520272, 3261440, 7073216, 15698944, 35840000].getD i.val 0

/-- Direct-product cardinality of a list of table entries. -/
def tableProduct (t : Fin 22 → ℕ) (dims : List (Fin 22)) : ℕ :=
  (dims.map t).prod

/-- Total ambient dimension of a list of factors (`i : Fin 22` represents dimension `i.val + 1`). -/
def productDim (dims : List (Fin 22)) : ℕ :=
  (dims.map fun i => i.val + 1).sum

/-- Exact list of dimensions `n < 135` where `simultaneousBound n` strictly exceeds every
direct product of entries from `secantTable`. -/
def earlyGains : List ℕ :=
  [23, 24, 26, 27, 29, 41, 42, 45, 47, 48, 53, 59, 60, 64, 65, 66, 69, 71, 72, 77, 78,
   81, 82, 83, 84, 85, 87, 89, 90, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106,
   107, 108, 109, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126,
   127, 128, 129, 130, 131, 132, 133]

end AffineCapSetBounds
