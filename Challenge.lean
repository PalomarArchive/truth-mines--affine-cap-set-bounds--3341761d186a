module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function
public import Mathlib.Data.ZMod.Basic

/-!
# Affine and Projective Ternary Cap Set Bounds (`Challenge.lean`)

Proof-free specification interface for Palomar Comparator verification. All
definitions are built directly from Mathlib primitives and are duplicated
verbatim in `AffineCapSetBounds/ChallengeDefs.lean`.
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

/-! ## Section 1: Definition Fidelity and Projective Reduction -/

/-- `IsCapSet S` is equivalent to forbidding `-(x + y) ∈ S` for every distinct pair `x, y ∈ S`. -/
theorem isCapSet_iff_forall_ne {d : ℕ} (S : Finset (TernarySpace d)) :
    IsCapSet S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → -(x + y) ∉ S := by sorry

/-- `IsCapSet S` is equivalent to containing no nontrivial 3-term arithmetic progression
`x, x + v, x + 2 • v` (`v ≠ 0`) in `AG(d, 3)`. -/
theorem isCapSet_iff_no_three_ap {d : ℕ} (S : Finset (TernarySpace d)) :
    IsCapSet S ↔
      ∀ x ∈ S, ∀ v : TernarySpace d, v ≠ 0 → x + v ∈ S → x + (2 : ZMod 3) • v ∉ S := by sorry

/-- Every cap set in the affine line `AG(1, 3)` has cardinality at most `2`. -/
theorem isCapSet_dim1_card_le_two (S : Finset (TernarySpace 1)) (h : IsCapSet S) :
    S.card ≤ 2 := by sorry

/-- Every projective cap in the projective line `PG(1, 3)` has cardinality at most `2`. -/
theorem isProjectiveCap_dim2_card_le_two (R : Finset (TernarySpace 2)) (h : IsProjectiveCap R) :
    R.card ≤ 2 := by sorry

/-- Any origin-avoiding, centrally symmetric cap set of size `2n` in `AG(d, 3)` yields a
projective cap of size `n` in `PG(d - 1, 3)`. -/
theorem projectivize {d n : ℕ} {S : Finset (TernarySpace d)} (hcap : IsCapSet S)
    (hcard : S.card = 2 * n) (hz : (0 : TernarySpace d) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ R : Finset (TernarySpace d), IsProjectiveCap R ∧ R.card = n := by sorry

/-! ## Section 2: Classical and Source-Formalized Affine Caps (`d = 7..11`) -/

/-- Certified `236`-point cap set in `AG(7, 3)` (Calderbank–Fishburn). -/
theorem cap7 : HasCap 7 236 := by sorry

/-- Certified `512`-point cap set in `AG(8, 3)` (FunSearch). -/
theorem cap8 : HasCap 8 512 := by sorry

/-- Certified `1,104`-point cap set in `AG(9, 3)` (Holden). -/
theorem cap9 : HasCap 9 1104 := by sorry

/-- Certified `2,432`-point cap set in `AG(10, 3)` (Edel). -/
theorem cap10 : HasCap 10 2432 := by sorry

/-- Certified `5,744`-point cap set in `AG(11, 3)` (Holden). -/
theorem cap11 : HasCap 11 5744 := by sorry

/-! ## Section 3: Secant-Extension, Extendable-Product, and Ovoid Affine Caps (`d = 12..22`) -/

/-- Certified `13,048`-point cap set in `AG(12, 3)`. -/
theorem cap12 : HasCap 12 13048 := by sorry

/-- Certified `27,776`-point cap set in `AG(13, 3)`. -/
theorem cap13 : HasCap 13 27776 := by sorry

/-- Certified `60,704`-point cap set in `AG(14, 3)`. -/
theorem cap14 : HasCap 14 60704 := by sorry

/-- Certified `129,792`-point cap set in `AG(15, 3)`. -/
theorem cap15 : HasCap 15 129792 := by sorry

/-- Certified origin-avoiding, centrally symmetric `296,192`-point cap set in `AG(16, 3)`. -/
theorem cap16_symmetric :
    ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ S.card = 296192 ∧
      (0 : TernarySpace 16) ∉ S ∧ ∀ x ∈ S, -x ∈ S := by sorry

/-- Certified `671,552`-point cap set in `AG(17, 3)`. -/
theorem cap17 : HasCap 17 671552 := by sorry

/-- Certified `1,520,272`-point cap set in `AG(18, 3)`. -/
theorem cap18 : HasCap 18 1520272 := by sorry

/-- Certified `3,261,440`-point cap set in `AG(19, 3)`. -/
theorem cap19 : HasCap 19 3261440 := by sorry

/-- Certified `7,073,216`-point cap set in `AG(20, 3)`. -/
theorem cap20 : HasCap 20 7073216 := by sorry

/-- Certified `15,698,944`-point cap set in `AG(21, 3)`. -/
theorem cap21 : HasCap 21 15698944 := by sorry

/-- Certified origin-avoiding, centrally symmetric `35,840,000`-point cap set in `AG(22, 3)`. -/
theorem cap22_symmetric :
    ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 35840000 ∧
      (0 : TernarySpace 22) ∉ S ∧ ∀ x ∈ S, -x ∈ S := by sorry

/-! ## Section 4: Projective Caps in `PG(13, 3)`, `PG(15, 3)`, and `PG(21, 3)` -/

/-- Certified `29,952`-point projective cap in `PG(13, 3)`. -/
theorem projective13 :
    ∃ R : Finset (TernarySpace 14), IsProjectiveCap R ∧ R.card = 29952 := by sorry

/-- Certified `148,096`-point projective cap in `PG(15, 3)`. -/
theorem projective15 :
    ∃ R : Finset (TernarySpace 16), IsProjectiveCap R ∧ R.card = 148096 := by sorry

/-- Certified `17,920,000`-point projective cap in `PG(21, 3)`. -/
theorem projective21 :
    ∃ R : Finset (TernarySpace 22), IsProjectiveCap R ∧ R.card = 17920000 := by sorry

/-! ## Section 5: Infinite-Dimension Simultaneous Substitution (`d ≥ 21`) and Product Closure -/

/-- Certified cap set of cardinality `simultaneousBound n` in every dimension `n ≥ 21`. -/
theorem hasCap_simultaneousBound {n : ℕ} (hn : 21 ≤ n) :
    HasCap n (simultaneousBound n) := by sorry

/-- Exact second-order recurrence satisfied by `simultaneousBound` for all `n ≥ 21`. -/
theorem simultaneousBound_recurrence {n : ℕ} (hn : 21 ≤ n) :
    simultaneousBound (n + 12) =
      112 * simultaneousBound (n + 6) + 384 * simultaneousBound n := by sorry

/-- First twelve values of `simultaneousBound` (`d = 21..32`). -/
theorem simultaneousBound_first_values :
    (List.range 12).map (fun i => simultaneousBound (21 + i)) =
      [15171584, 34250752, 76666880, 171950080, 361791488, 796459008,
       1770782720, 3949133824, 8841986048, 19830931456, 41725263872, 91855257600] := by sorry

/-- Additional simultaneous-substitution caps in dimensions `32` and `37` strictly exceeding
`simultaneousBound 32` and `simultaneousBound 37`. -/
theorem cap32_and_cap37 :
    HasCap 32 91884617728 ∧ simultaneousBound 32 < 91884617728 ∧
    HasCap 37 4813098057728 ∧ simultaneousBound 37 < 4813098057728 := by sorry

/-- Explicit exponential lower bound `simultaneousBound n > (5513 / 2500)^n = (2.2052)^n` for
all `n ≥ 159`, with sharp threshold at `n = 158`. -/
theorem simultaneousBound_growth :
    (∀ {n : ℕ}, 159 ≤ n → 5513 ^ n < 2500 ^ n * simultaneousBound n) ∧
    2500 ^ 158 * simultaneousBound 158 < 5513 ^ 158 := by sorry

/-- Exact classification of every dimension `n` where `simultaneousBound n` strictly exceeds all
direct products of entries from `secantTable`. -/
theorem secant_product_iff (n : ℕ) :
    (∀ dims : List (Fin 22), productDim dims = n →
      tableProduct secantTable dims < simultaneousBound n) ↔
    n ∈ earlyGains ∨ 135 ≤ n := by sorry

/-- In every dimension `n ∈ earlyGains ∨ 135 ≤ n`, a certified cap of cardinality
`simultaneousBound n` strictly exceeds every direct product from `secantTable`. -/
theorem beats_secant_products {n : ℕ} (h : n ∈ earlyGains ∨ 135 ≤ n) :
    ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = simultaneousBound n ∧
      ∀ dims : List (Fin 22), productDim dims = n →
        tableProduct secantTable dims < S.card := by sorry

/-- Sharpness of the threshold `135`: a direct product from `secantTable` exceeds
`simultaneousBound 134` at dimension `134`. -/
theorem last_secant_product_exception :
    ∃ dims : List (Fin 22), productDim dims = 134 ∧
      simultaneousBound 134 < tableProduct secantTable dims := by sorry

/-! ## Section 6: Affine-Centroid Reflection-Lift Obstruction on Hill's Cap -/

/-- Any affine bijection `x ↦ L x + b` preserving a finite subset `S ⊆ AG(d, 3)` with zero
centroid (`∑ x ∈ S, x = 0`) and `(S.card : ZMod 3) ≠ 0` fixes the origin (`b = 0`). -/
theorem affineMap_fixes_origin_of_zero_sum {d : ℕ} {S : Finset (TernarySpace d)}
    (hCard : (S.card : ZMod 3) ≠ 0) (hSum : ∑ x ∈ S, x = 0)
    {L : TernarySpace d → TernarySpace d}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b : TernarySpace d}
    (hInj : Set.InjOn (fun x => L x + b) S)
    (hImg : S.image (fun x => L x + b) = S) :
    b = 0 := by sorry

/-- Hill's `hillCap` is a `112`-point cap set in `AG(6, 3)`. -/
theorem hillCap_isCapSet_and_card : IsCapSet hillCap ∧ hillCap.card = 112 := by sorry

/-- Every linear codimension-`2` subspace of `AG(6, 3)` meets `hillCap` in at most `16` points. -/
theorem hillCap_linearCodim2_card_le {u v : TernarySpace 6}
    (hu : u ≠ 0) (hIndep : ∀ c : ZMod 3, v ≠ fun i => c * u i) :
    (hillCap.filter (fun x => dot6 u x = 0 ∧ dot6 v x = 0)).card ≤ 16 := by sorry

/-- Contrast with the linear bound `≤ 16`: an explicit noncentral affine codimension-`2` flat in
`AG(6, 3)` meets `hillCap` in `18` points. -/
theorem hillCap_noncentral_codim2_card :
    (hillCap.filter (fun x => x 2 + x 3 + x 4 = 1 ∧ x 1 + x 4 + x 5 = 1)).card = 18 := by sorry

/-- Affine-centroid reflection-lift obstruction on `hillCap`: any affine automorphism `x ↦ L x + b`
of `hillCap` whose fixed-point set lies inside an affine codimension-`2` flat satisfies `b = 0`
and has reflection-lift cardinality `4 * (|hillCap| + |Fix|) ≤ 512`. -/
theorem hillCap_affine_reflectionLift_le_512
    {L : TernarySpace 6 → TernarySpace 6}
    (hZero : L 0 = 0) (hAdd : ∀ x y, L (x + y) = L x + L y)
    {b u v : TernarySpace 6} {d₁ d₂ : ZMod 3}
    (hInj : Set.InjOn (fun x => L x + b) hillCap)
    (hImg : hillCap.image (fun x => L x + b) = hillCap)
    (hu : u ≠ 0) (hIndep : ∀ c : ZMod 3, v ≠ fun i => c * u i)
    (hFixSub : ∀ x : TernarySpace 6, L x + b = x → dot6 u x = d₁ ∧ dot6 v x = d₂) :
    b = 0 ∧
    4 * (hillCap.card + (hillCap.filter (fun x => L x + b = x)).card) ≤ 512 := by sorry

end AffineCapSetBounds
