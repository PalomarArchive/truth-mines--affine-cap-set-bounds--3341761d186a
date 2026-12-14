module

public import AffineCapSetBounds.ChallengeDefs
public import AffineCapSetBounds.CapSetFoundations
public import AffineCapSetBounds.HillAndCalderbankIngredients
public import AffineCapSetBounds.ReflectionAndExtendedProducts
public import AffineCapSetBounds.NoncentralSubstitutionRecords
public import AffineCapSetBounds.SecantExtension
public import AffineCapSetBounds.ExtendableProducts
public import AffineCapSetBounds.TwoColourings
public import AffineCapSetBounds.HillColourings
public import AffineCapSetBounds.OvoidColourings
public import AffineCapSetBounds.SecantBounds
public import AffineCapSetBounds.ProjectiveCaps
public import AffineCapSetBounds.SimultaneousSubstitution
public import AffineCapSetBounds.CapSectionRecurrence
public import AffineCapSetBounds.CapProductComparison
public import AffineCapSetBounds.SecantProductComparison

/-!
# Affine and Projective Ternary Cap Set Bounds

Root library module assembling and exporting all 37 declarations compared
against `Challenge.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace AffineCapSetBounds

/-! ## Section 1: Definition Fidelity and Projective Reduction -/

theorem isProjectiveCap_dim2_card_le_two (R : Finset (TernarySpace 2)) (h : IsProjectiveCap R) :
    R.card ≤ 2 :=
  SecantExtension.isProjectiveCap_dim2_card_le_two R h

theorem projectivize {d n : ℕ} {S : Finset (TernarySpace d)} (hcap : IsCapSet S)
    (hcard : S.card = 2 * n) (hz : (0 : TernarySpace d) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ R : Finset (TernarySpace d), IsProjectiveCap R ∧ R.card = n :=
  SecantExtension.projectivize hcap hcard hz hs

/-! ## Section 2: Classical and Source-Formalized Affine Caps (`d = 7..11`) -/

theorem cap7 : HasCap 7 236 :=
  ⟨calderbankFishburnCap, calderbankFishburnCap_isCapSet, card_calderbankFishburnCap⟩

theorem cap8 : HasCap 8 512 :=
  ⟨funsearchCap8, funsearchCap8_isCapSet, card_funsearchCap8⟩

theorem cap9 : HasCap 9 1104 :=
  ⟨holdenCap9, holdenCap9_isCapSet, card_holdenCap9⟩

theorem cap10 : HasCap 10 2432 :=
  ⟨edelCap10, edelCap10_isCapSet, card_edelCap10⟩

theorem cap11 : HasCap 11 5744 := by
  obtain ⟨S, hcap, hcard, _⟩ := exists_holdenCap11
  exact ⟨S, hcap, hcard⟩

/-! ## Section 3: Secant-Extension, Extendable-Product, and Ovoid Affine Caps (`d = 12..22`) -/

theorem cap12 : HasCap 12 13048 :=
  SecantExtension.cap12

theorem cap13 : HasCap 13 27776 :=
  SecantExtension.cap13

theorem cap14 : HasCap 14 60704 :=
  SecantExtension.cap14

theorem cap15 : HasCap 15 129792 :=
  SecantExtension.cap15

theorem cap16_symmetric :
    ∃ S : Finset (TernarySpace 16), IsCapSet S ∧ S.card = 296192 ∧
      (0 : TernarySpace 16) ∉ S ∧ ∀ x ∈ S, -x ∈ S :=
  SecantExtension.cap16

theorem cap17 : HasCap 17 671552 :=
  SecantExtension.cap17

theorem cap18 : HasCap 18 1520272 :=
  SecantExtension.cap18

theorem cap19 : HasCap 19 3261440 :=
  SecantExtension.cap19

theorem cap20 : HasCap 20 7073216 :=
  SecantExtension.cap20

theorem cap21 : HasCap 21 15698944 :=
  SecantExtension.cap21

theorem cap22_symmetric :
    ∃ S : Finset (TernarySpace 22), IsCapSet S ∧ S.card = 35840000 ∧
      (0 : TernarySpace 22) ∉ S ∧ ∀ x ∈ S, -x ∈ S :=
  SecantExtension.cap22

/-! ## Section 4: Projective Caps in `PG(13, 3)`, `PG(15, 3)`, and `PG(21, 3)` -/

theorem projective13 :
    ∃ R : Finset (TernarySpace 14), IsProjectiveCap R ∧ R.card = 29952 :=
  SecantExtension.projective13

theorem projective15 :
    ∃ R : Finset (TernarySpace 16), IsProjectiveCap R ∧ R.card = 148096 :=
  SecantExtension.projective15

theorem projective21 :
    ∃ R : Finset (TernarySpace 22), IsProjectiveCap R ∧ R.card = 17920000 :=
  SecantExtension.projective21

/-! ## Section 5: Infinite-Dimension Simultaneous Substitution (`d ≥ 21`) and Product Closure -/

theorem hasCap_simultaneousBound {n : ℕ} (hn : 21 ≤ n) :
    HasCap n (simultaneousBound n) := by
  rw [Simultaneous.simultaneousBound_eq_bound hn]
  exact Simultaneous.hasCap_bound hn

theorem simultaneousBound_recurrence {n : ℕ} (hn : 21 ≤ n) :
    simultaneousBound (n + 12) =
      112 * simultaneousBound (n + 6) + 384 * simultaneousBound n := by
  rw [Simultaneous.simultaneousBound_eq_bound hn,
      Simultaneous.simultaneousBound_eq_bound (by omega),
      Simultaneous.simultaneousBound_eq_bound (by omega)]
  exact Simultaneous.bound_recurrence hn

theorem simultaneousBound_first_values :
    (List.range 12).map (fun i => simultaneousBound (21 + i)) =
      [15171584, 34250752, 76666880, 171950080, 361791488, 796459008,
       1770782720, 3949133824, 8841986048, 19830931456, 41725263872, 91855257600] := by
  decide +kernel

theorem cap32_and_cap37 :
    HasCap 32 91884617728 ∧ simultaneousBound 32 < 91884617728 ∧
    HasCap 37 4813098057728 ∧ simultaneousBound 37 < 4813098057728 := by
  rw [Simultaneous.simultaneousBound_eq_bound (by decide),
      Simultaneous.simultaneousBound_eq_bound (by decide)]
  exact ⟨Simultaneous.cap_32.1, Simultaneous.cap_32.2,
    Simultaneous.cap_37.1, Simultaneous.cap_37.2⟩

theorem simultaneousBound_growth :
    (∀ {n : ℕ}, 159 ≤ n → 5513 ^ n < 2500 ^ n * simultaneousBound n) ∧
    2500 ^ 158 * simultaneousBound 158 < 5513 ^ 158 := by
  refine ⟨fun {n} hn => ?_, ?_⟩
  · rw [Simultaneous.simultaneousBound_eq_bound (by omega)]
    exact Simultaneous.bound_growth_stronger hn
  · rw [Simultaneous.simultaneousBound_eq_bound (by decide)]
    exact Simultaneous.bound_before_threshold.2

theorem secant_product_iff (n : ℕ) :
    (∀ dims : List (Fin 22), productDim dims = n →
      tableProduct secantTable dims < simultaneousBound n) ↔
    n ∈ earlyGains ∨ 135 ≤ n :=
  Simultaneous.secant_product_iff n

theorem beats_secant_products {n : ℕ} (h : n ∈ earlyGains ∨ 135 ≤ n) :
    ∃ S : Finset (TernarySpace n), IsCapSet S ∧ S.card = simultaneousBound n ∧
      ∀ dims : List (Fin 22), productDim dims = n →
        tableProduct secantTable dims < S.card :=
  Simultaneous.beats_secant_products h

theorem last_secant_product_exception :
    ∃ dims : List (Fin 22), productDim dims = 134 ∧
      simultaneousBound 134 < tableProduct secantTable dims :=
  Simultaneous.last_exception

/-! ## Section 6: Affine-Centroid Reflection-Lift Obstruction on Hill's Cap -/

theorem hillCap_isCapSet_and_card : IsCapSet hillCap ∧ hillCap.card = 112 :=
  ⟨hillCap_isCapSet, card_hillCap⟩

end AffineCapSetBounds
