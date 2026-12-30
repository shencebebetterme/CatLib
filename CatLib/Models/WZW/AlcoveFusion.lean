/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:37:33 +08:00
-/
module

public import CatLib.Models.WZW.KacWalton
public import CatLib.Models.WZW.TiltingQuotient
public import CatLib.Modular.VerlindeOver
import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Modular data of the quotient of the alcove tensor category

The comparison with the native WZW category identifies the chosen simples,
their twists, the normalized S-matrix and the tensor multiplicities. Both
the normalized Verlinde formula and the affine Kac–Walton formula compute
the intertwiner dimensions in this quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.AlcoveQuotient
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1400000

variable (t : DynkinType) (k : ℕ)
local notation "F" => alcoveComparison t k
local notation "Q" => AlcoveQuotient t k
local notation "r" => RibbonCategory.ribbon (C := Q)
local notation "M" => quantumModel t k

theorem twist (a : Weight t k) :
    (r).θ.hom.app (alcoveSimple a) = a.twist • 𝟙 (alcoveSimple a) := by
  apply (F).map_injective
  rw [Functor.map_smul]
  exact (alcoveComparison_twist t k (alcoveSimple a)).trans
    (((M).twist a).trans (congrArg (a.twist • ·) ((F).map_id (alcoveSimple a)).symm))

/-- The quotient as a labelled WZW model with the projected twist. -/
def model : Model t k where
  C := Q
  labels := alcoveQuotientLabels t k
  line := alcoveSimple
  repIso := alcoveSimpleIso t k
  twist := twist t k

theorem normalizedS :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((r).sMatrix ℂ).submatrix (alcoveQuotientLabels t k) (alcoveQuotientLabels t k) =
        t.normalizedS k := by
  ext i j
  have e : (RibbonCategory.ribbon (C := W t k)).sMatrix ℂ
      (SimpleClass.mapEquivalence (F) (alcoveQuotientLabels t k i))
      (SimpleClass.mapEquivalence (F) (alcoveQuotientLabels t k j)) =
      (r).sMatrix ℂ (alcoveQuotientLabels t k i) (alcoveQuotientLabels t k j) :=
    TensorCategory.sMatrix_map ℂ (F) (alcoveComparison_twist t k) _ _
  rw [alcoveQuotientLabels_map, alcoveQuotientLabels_map] at e
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, ← e]
  exact congrFun (congrFun (quantumModel_normalizedS t k) i) j

theorem finrank (a b c : Weight t k) :
    Module.finrank ℂ (alcoveSimple c ⟶ alcoveSimple a ⊗ alcoveSimple b) =
      Module.finrank ℂ ((M).line c ⟶ (M).line a ⊗ (M).line b) :=
  (fusionMultiplicity_map ℂ (F) (alcoveSimple a) (alcoveSimple b) (alcoveSimple c)).symm

theorem kacWalton (a b c : Weight t k) :
    (Module.finrank ℂ (alcoveSimple c ⟶ alcoveSimple a ⊗ alcoveSimple b) : ℤ) =
      ∑ᶠ p : t.AffineIndex, t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ) := by
  rw [finrank, quantumModel_kacWalton]

/-- The normalized Verlinde formula in simple classes, valid for either
choice of the square root of the global dimension. -/
theorem verlinde (D : ℂ)
    (hD : D ^ 2 = ∑ᶠ x : SimpleClass Q, ribbonSimpleDimensionOver ℂ (r) x ^ 2)
    (a b c : SimpleClass Q) :
    let S := (r).sMatrix ℂ
    (Module.finrank ℂ (c.rep ⟶ a.rep ⊗ b.rep) : ℂ) =
      ∑ᶠ x : SimpleClass Q, S a x / D * (S b x / D) * (S (fusionDualClass ℂ c) x / D) /
        (S (fusionUnitClass ℂ) x / D) := by
  let := Fintype.ofEquiv (Weight t k) (alcoveQuotientLabels t k)
  rw [finsum_eq_sum_of_fintype] at hD
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  exact categorical_verlinde_normalized_over ℂ (r) (alcoveQuotient_modular t k).modular hD a b c

end CatLib.WZW.AlcoveQuotient
