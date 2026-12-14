# Lower Bounds for Affine and Projective Ternary Cap Sets and an Affine-Centroid Reflection-Lift Obstruction on Hill's Cap

Standalone Lean 4.35.0 formalization over Mathlib proving constructive lower bounds for affine
ternary cap sets in `AG(d, 3) = (ZMod 3)^d` across dimensions `d = 6..22` (plus `d = 32, 37`),
projective caps in `PG(13, 3)`, `PG(15, 3)`, and `PG(21, 3)`, an infinite-dimension
simultaneous-substitution family for all `d ≥ 21` with an exact product-closure classification
against a 22-entry reference table, and an affine-centroid reflection-lift obstruction theorem
for Hill's `112`-cap in `AG(6, 3)`.

## Mathematical Context

A **cap set** in the `d`-dimensional ternary affine space `AG(d, 3) = (ZMod 3)^d` is a subset `S`
containing no affine line—equivalently, no three distinct points `x, y, z ∈ S` with `x + y + z = 0`
(or no nontrivial 3-term arithmetic progression `x, x + v, x + 2 • v` with `v ≠ 0`). A **projective
cap** in `PG(d - 1, 3)` is a set of projective points with no three collinear, represented in
homogeneous coordinates as a set `R ⊆ (ZMod 3)^d \ {0}` with no opposite pair `-x ∈ R` and no
three distinct vectors satisfying `a • x + b • y + c • z = 0` for nonzero scalars `a, b, c ∈ ZMod 3`.

- **Classical and finite-dimensional foundations**: R. Hill (*Discrete Mathematics* 22(2), 1978,
  111–137, `doi:10.1016/0012-365x(78)90120-6`) constructed the `56`-cap in `PG(5, 3)` whose central
  double in `AG(6, 3)` is the `112`-cap (`hillCap`), later proved optimal by A. Potechin (*Designs,
  Codes and Cryptography* 46(3), 2008, 243–259, `doi:10.1007/s10623-007-9132-z`). A. C. Mukhopadhyay
  (*Journal of Combinatorial Theory, Series A* 25(1), 1978, 1–13,
  `doi:10.1016/0097-3165(78)90026-2`), A. R. Calderbank and P. C. Fishburn (*Designs, Codes and
  Cryptography* 4(3), 1994, 203–211, `doi:10.1007/bf01388452`, `236` in `AG(7, 3)`), and Y. Edel
  and J. Bierbrauer (*Designs, Codes and Cryptography* 23(2), 2001, 197–212,
  `doi:10.1023/a:1011216716700`, `2,432` in `AG(10, 3)`) developed product and layered constructions
  in small dimensions.
- **Recent finite-dimensional and asymptotic bounds**: J. Ellenberg and D. Gijswijt (*Annals of
  Mathematics* 185(1), 2017, 339–343, `doi:10.4007/annals.2017.185.1.8`) established the exponential
  upper bound `O(2.756^n)`. On the lower-bound side, Y. Edel (*Designs, Codes and Cryptography*
  31(1), 2004, 5–14, `doi:10.1023/a:1027365901231`) proved `(2.217389)^n` asymptotically and
  F. Tyrrell (*New Lower Bounds for Cap Sets*, `arXiv:2209.10045`, 2022) improved the asymptotic
  lower bound to `2.218^n`. In fixed dimensions, B. Romera-Paredes et al. (*Nature* 625, 2024,
  468–475, `doi:10.1038/s41586-023-06924-6`) constructed a `512`-cap in `AG(8, 3)`, M. Holden
  (*Large caps in F_3^9 and F_3^{11}*, `arXiv:2611.19543`, 2026) constructed caps of size `1,104`
  in `AG(9, 3)` and `5,744` in `AG(11, 3)`, and I. Karapetyan and K. Karapetyan (CSIT 2025,
  `doi:10.51408/csit2025_23`; CODASSCA 2026, `doi:10.1109/codassca69992.2026.00058`) reported
  additional explicit medium-dimensional constructions.
- **Scope boundary**: This repository formalizes explicit constructive lower bounds in `AG(d, 3)`
  and `PG(d - 1, 3)` together with the affine-centroid reflection-lift obstruction on `hillCap`.
  It does **not** prove upper bounds or optimality for maximum cap sizes in `AG(d, 3)` (`d ≥ 7`),
  which remain open. Asymptotically, the recursive family `simultaneousBound n` grows with
  exponential base `(56 + √3520)^(1 / 6) ≈ 2.206261` (while `simultaneousBound_growth` establishes
  the explicit uniform lower bound `(5513 / 2500)^n = (2.2052)^n` for all `n ≥ 159`, sharp at
  `n = 158`); this does **not** surpass Tyrrell's asymptotic lower bound `2.218^n` for sufficiently
  large `n`. The product-closure classification (`secant_product_iff`,
  `beats_secant_products`, `last_secant_product_exception`) is strictly relative to arbitrary direct
  products of the fixed 22-entry table `secantTable` (`d = 1..22`), not all constructions in the
  literature.

## Main Verified Theorems (`Challenge.lean`)

All 37 declarations below are stated in [`Challenge.lean`](Challenge.lean) using only proof-free
local definitions built over Mathlib primitives and proved in [`Solution.lean`](Solution.lean) (via
`AffineCapSetBounds`) with zero `sorry`, zero `native_decide`, and only the three standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Declaration | Statement |
| :--- | :--- |
| `AffineCapSetBounds.isCapSet_iff_forall_ne` | `IsCapSet S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → -(x + y) ∉ S` |
| `AffineCapSetBounds.isCapSet_iff_no_three_ap` | `IsCapSet S ↔ ∀ x ∈ S, ∀ v ≠ 0, x + v ∈ S → x + (2 : ZMod 3) • v ∉ S` |
| `AffineCapSetBounds.isCapSet_dim1_card_le_two` | `∀ S : Finset (TernarySpace 1), IsCapSet S → S.card ≤ 2` |
| `AffineCapSetBounds.isProjectiveCap_dim2_card_le_two` | `∀ R : Finset (TernarySpace 2), IsProjectiveCap R → R.card ≤ 2` |
| `AffineCapSetBounds.projectivize` | Origin-avoiding symmetric `2n`-cap in `AG(d, 3)` yields an `n`-cap in `PG(d - 1, 3)` |
| `AffineCapSetBounds.cap7` | `HasCap 7 236` |
| `AffineCapSetBounds.cap8` | `HasCap 8 512` |
| `AffineCapSetBounds.cap9` | `HasCap 9 1104` |
| `AffineCapSetBounds.cap10` | `HasCap 10 2432` |
| `AffineCapSetBounds.cap11` | `HasCap 11 5744` |
| `AffineCapSetBounds.cap12` | `HasCap 12 13048` |
| `AffineCapSetBounds.cap13` | `HasCap 13 27776` |
| `AffineCapSetBounds.cap14` | `HasCap 14 60704` |
| `AffineCapSetBounds.cap15` | `HasCap 15 129792` |
| `AffineCapSetBounds.cap16_symmetric` | Origin-avoiding symmetric `296,192`-cap in `AG(16, 3)` |
| `AffineCapSetBounds.cap17` | `HasCap 17 671552` |
| `AffineCapSetBounds.cap18` | `HasCap 18 1520272` |
| `AffineCapSetBounds.cap19` | `HasCap 19 3261440` |
| `AffineCapSetBounds.cap20` | `HasCap 20 7073216` |
| `AffineCapSetBounds.cap21` | `HasCap 21 15698944` |
| `AffineCapSetBounds.cap22_symmetric` | Origin-avoiding symmetric `35,840,000`-cap in `AG(22, 3)` |
| `AffineCapSetBounds.projective13` | `∃ R : Finset (TernarySpace 14), IsProjectiveCap R ∧ R.card = 29952` |
| `AffineCapSetBounds.projective15` | `∃ R : Finset (TernarySpace 16), IsProjectiveCap R ∧ R.card = 148096` |
| `AffineCapSetBounds.projective21` | `∃ R : Finset (TernarySpace 22), IsProjectiveCap R ∧ R.card = 17920000` |
| `AffineCapSetBounds.hasCap_simultaneousBound` | `∀ {n}, 21 ≤ n → HasCap n (simultaneousBound n)` |
| `AffineCapSetBounds.simultaneousBound_recurrence` | `∀ {n}, 21 ≤ n → simultaneousBound (n + 12) = 112 * simultaneousBound (n + 6) + 384 * simultaneousBound n` |
| `AffineCapSetBounds.simultaneousBound_first_values` | Exact values of `simultaneousBound (21 + i)` for `i = 0..11` |
| `AffineCapSetBounds.cap32_and_cap37` | `HasCap 32 91884617728` and `HasCap 37 4813098057728`, both strictly exceeding `simultaneousBound` |
| `AffineCapSetBounds.simultaneousBound_growth` | `5513 ^ n < 2500 ^ n * simultaneousBound n` for all `n ≥ 159`, sharp at `n = 158` |
| `AffineCapSetBounds.secant_product_iff` | `(∀ dims, productDim dims = n → tableProduct secantTable dims < simultaneousBound n) ↔ n ∈ earlyGains ∨ 135 ≤ n` |
| `AffineCapSetBounds.beats_secant_products` | Certified cap of size `simultaneousBound n` beating all `secantTable` products for `n ∈ earlyGains ∨ 135 ≤ n` |
| `AffineCapSetBounds.last_secant_product_exception` | `∃ dims, productDim dims = 134 ∧ simultaneousBound 134 < tableProduct secantTable dims` |
| `AffineCapSetBounds.affineMap_fixes_origin_of_zero_sum` | Origin-fixing theorem for affine bijections preserving zero-centroid sets with `(S.card : ZMod 3) ≠ 0` |
| `AffineCapSetBounds.hillCap_isCapSet_and_card` | `IsCapSet hillCap ∧ hillCap.card = 112` |
| `AffineCapSetBounds.hillCap_linearCodim2_card_le` | Every linear codimension-`2` subspace meets `hillCap` in at most `16` points |
| `AffineCapSetBounds.hillCap_noncentral_codim2_card` | Explicit noncentral affine codimension-`2` flat meeting `hillCap` in `18` points |
| `AffineCapSetBounds.hillCap_affine_reflectionLift_le_512` | Any affine automorphism of `hillCap` with codimension-`2` fixed flat has `b = 0` and reflection-lift size `≤ 512` |

Companion declarations compiled sorry-free in `AffineCapSetBounds/` outside `comparator.json`
include intermediate noncentral-substitution bounds in `NoncentralSubstitutionRecords`, the
superseded `benchmark`-table comparison in `CapProductComparison`, and explicit maximizer
factorizations (`first_gains`, `first_maximizers`, `product_max`) in `SecantProductComparison`.

## Module and Declaration Index

| Module | Verified Public Definitions and Declarations |
| :--- | :--- |
| `Challenge.lean` | Proof-free public interface (`TernarySpace`, `IsCapSet`, `HasCap`, `IsProjectiveCap`, `dot6`, `hillSupports`, `hillCap`, `recurrenceSizes`, `simultaneousTerm`, `simultaneousBound`, `secantTable`, `tableProduct`, `productDim`, `earlyGains`) and all 37 compared theorem declarations |
| `AffineCapSetBounds/ChallengeDefs.lean` | Byte-identical mirror of `Challenge.lean`'s imports and 14 public definitions |
| `AffineCapSetBounds/CapSetFoundations.lean` | `isCapSet_iff_forall_ne`, `isCapSet_iff_no_three_ap`, `isCapSet_dim1_card_le_two`, `concatSet`, `IsAffineSplit`, `IsPairwiseCapTriple`, `coordSubst`, `coordSubst_isCapSet`, `card_coordSubst_balanced`, `affineMap_fixes_origin_of_zero_sum` |
| `AffineCapSetBounds/HillAndCalderbankIngredients.lean` | `threeLayerSet`, `threeLayerCap_isCapSet`, `encode6`, `decode6`, `hillCap_eq_union`, `hillCap_eq_lift6`, `hillCap_isCapSet`, `card_hillCap`, `hill_isPairwiseCapTriple`, `calderbankFishburnCap`, `calderbankFishburnCap_isCapSet`, `card_calderbankFishburnCap`, `calderbank_isPairwiseCapTriple` |
| `AffineCapSetBounds/ReflectionAndExtendedProducts.lean` | `encode4`, `decode4`, `reflectionLift`, `reflectionLift_isCapSet`, `card_reflectionLift`, `funsearchCap8`, `holdenCap9`, `threeProductSet`, `edelCap10` |
| `AffineCapSetBounds/NoncentralSubstitutionRecords.lean` | `subst6`, `subst7`, `exists_holdenCap11`, `edelCap12`, `exists_cap14Record`, `hillCap_linearCodim2_card_le`, `hillCap_noncentral_codim2_card`, `hillCap_affine_reflectionLift_le_512` (plus intermediate companion bounds) |
| `AffineCapSetBounds/SecantExtension.lean` | `SecantExtension.red`, `SecantExtension.blue`, `SecantExtension.extra`, `SecantExtension.partition`, `SecantExtension.checkSecants` |
| `AffineCapSetBounds/ExtendableProducts.lean` | `ExtendableTriple`, `ExtendableTriple.attach`, `ExtendableTriple.product`, `hillTriple`, `liftedTriple` |
| `AffineCapSetBounds/TwoColourings.lean` | `TwoColourings.Pattern`, `TwoColourings.Pattern.cap`, `TwoColourings.Pattern.isCapSet` |
| `AffineCapSetBounds/HillColourings.lean` | `Hill.pattern`, `Hill.card` |
| `AffineCapSetBounds/OvoidColourings.lean` | `Ovoid.pattern`, `Ovoid.card`, `Ovoid.zero_notMem`, `Ovoid.symmetric` |
| `AffineCapSetBounds/SecantBounds.lean` | `SecantExtension.cap12`, `cap13`, `cap14`, `cap15`, `cap16`, `cap17`, `cap18`, `cap19`, `cap20`, `cap21`, `cap22` |
| `AffineCapSetBounds/ProjectiveCaps.lean` | `SecantExtension.isProjectiveCap_dim2_card_le_two`, `projectivize`, `projective13`, `projective15`, `projective21` |
| `AffineCapSetBounds/SimultaneousSubstitution.lean` | `Simultaneous.form`, `Simultaneous.Separates`, `Simultaneous.expand`, `Simultaneous.expand_cap`, `Simultaneous.expand_card`, `Simultaneous.expand_avoid` |
| `AffineCapSetBounds/CapSectionRecurrence.lean` | `Simultaneous.HasSection`, `HasSection.step`, `sizes_recurrence`, `HasSection.iterate`, `hill_layers`, `calderbank_section`, `holden_section`, `single_section`, `double_section`, `triple_section`, `quadruple_section`, `quintuple_section` |
| `AffineCapSetBounds/CapProductComparison.lean` | `Simultaneous.hasCap_bound`, `bound_recurrence`, `cap_32`, `cap_37`, `bound_growth_stronger`, `bound_before_threshold`, `simultaneousBound_eq_bound` (plus companion `benchmark`-table theorems) |
| `AffineCapSetBounds/SecantProductComparison.lean` | `Simultaneous.window`, `product_le_window`, `secant_product_iff`, `beats_secant_products`, `last_exception` (plus companion `first_gains`, `first_maximizers`, `product_max`) |
| `AffineCapSetBounds.lean` | Root library re-exporting all 16 submodules and assembling the 37 compared declarations |
| `Solution.lean` | Thin top-level entry point re-exporting `AffineCapSetBounds` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Formalized and Adapted Sources

- **R. Hill**, *Caps and codes*, Discrete Mathematics **22**(2) (1978), 111–137,
  `doi:10.1016/0012-365x(78)90120-6`.
- **A. C. Mukhopadhyay**, *Lower bounds on `mt(r, s)`*, Journal of Combinatorial Theory, Series A
  **25**(1) (1978), 1–13, `doi:10.1016/0097-3165(78)90026-2`.
- **A. R. Calderbank and P. C. Fishburn**, *Maximal three-independent subsets of `{0, 1, 2}^n`*,
  Designs, Codes and Cryptography **4**(3) (1994), 203–211, `doi:10.1007/bf01388452`.
- **Y. Edel and J. Bierbrauer**, *Large Caps in Small Spaces*, Designs, Codes and Cryptography
  **23**(2) (2001), 197–212, `doi:10.1023/a:1011216716700`.
- **Y. Edel**, *Extensions of Generalized Product Caps*, Designs, Codes and Cryptography **31**(1)
  (2004), 5–14, `doi:10.1023/a:1027365901231`.
- **F. Tyrrell**, *New Lower Bounds for Cap Sets*, `arXiv:2209.10045` (2022).
- **B. Romera-Paredes, M. Barekatain, A. Novikov, M. Balog, M. P. Kumar, E. Dupont, F. J. R. Ruiz,
  J. S. Ellenberg, P. Wang, O. Fawzi, P. Kohli, and A. Fawzi**, *Mathematical discoveries from
  program search with large language models*, Nature **625** (2024), 468–475,
  `doi:10.1038/s41586-023-06924-6`.
- **M. Holden**, *Large caps in `F_3^9` and `F_3^{11}`*, `arXiv:2611.19543` (2026).

### Background Literature

- **A. Potechin**, *Maximal caps in `AG(6, 3)`*, Designs, Codes and Cryptography **46**(3) (2008),
  243–259, `doi:10.1007/s10623-007-9132-z`.
- **J. Ellenberg and D. Gijswijt**, *On large subsets of `F_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics **185**(1) (2017), 339–343,
  `doi:10.4007/annals.2017.185.1.8`.
- **I. Karapetyan and K. Karapetyan**, *About Some Large Cap Sets*, CSIT 2025,
  `doi:10.51408/csit2025_23`.
- **I. Karapetyan and K. Karapetyan**, *A New Method for Constructing Cap Sets*, CODASSCA 2026,
  `doi:10.1109/codassca69992.2026.00058` (also circulated as `arXiv:2601.16917`).

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata.

## License

MIT — see [`LICENSE`](LICENSE).
