/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:08:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumGap
public import CatLib.FusionCategory.Frobenius.StageVacuum
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # The positive dimension of the central Galois vacuum -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ


theorem fp_codegree :
    dualCodegree (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)) = (F) := by
  let χ := fusionFPCharacter (C := C) ℂ
  have pos (i : I) : 0 < χ (GrothendieckRing.of i.rep) := by
    rw [show χ = fusionFPCharacter ℂ from rfl,fusionFPCharacter_of]
    exact fusionFPDim_rep_pos ℂ _
  rw [ModularDimension.globalFPDim_of_character χ pos]
  change dualCodegree (Complex.ofRealHom.comp χ) = _
  simp only [dualCodegree,RingHom.comp_apply,ModularDimension.character_rightDual χ pos]
  simp [sq]

theorem fp_positive (σ : A) : IsTotallyPositiveAlgebraic (σ (F)) := by
  let χ := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  have e : dualCodegree (σ.toRingEquiv.toRingHom.comp χ) = σ (dualCodegree χ) := by
    simp [dualCodegree]
  rw [← fp_codegree,← e]
  exact dualCodegree_totallyPositive _

theorem fp_object_bound (X : C) (τ : A) :
    ‖τ (fusionFPDim ℂ X : ℂ)‖ ≤ fusionFPDim ℂ X := by
  let χ := fusionFPCharacter (C := C) ℂ
  have pos (i : I) : 0 < χ (GrothendieckRing.of i.rep) := by
    simp [χ,fusionFPDim_rep_pos]
  simpa [χ] using norm_character_le_positive
    (τ.toRingEquiv.toRingHom.comp (Complex.ofRealHom.comp χ)) χ pos X

theorem fp_ratio_moves {σ : A} (mv : σ (F) ≠ (F)) : σ ((F) / σ (F)) ≠ (F) / σ (F) := by
  have pos : IsTotallyPositiveAlgebraic (F) := fp_positive (C := C) (1 : A)
  have alg : IsIntegral ℤ (F) := (globalFPDim_integral C).map Complex.ofRealHom.toIntAlgHom
  let : FiniteDimensional ℚ ℚ⟮(F)⟯ := adjoin.finiteDimensional (alg.tower_top («A» := ℚ))
  exact fun fix => mv (fixed_quotient (mem_adjoin_simple_self ℚ (F)) pos σ (fp_positive σ) fix)

theorem fp_vacuum_gap (σ : A) (mv : σ (F) ≠ (F)) (X : C)
    (eq : (fusionFPDim ℂ X : ℂ) = (F) / σ (F))
    (small : fusionFPDim ℂ X ≤ 31/10) :
    fusionFPDim ℂ X ^ 2 - 3 * fusionFPDim ℂ X + 1 = 0 := by
  have pos : IsTotallyPositiveAlgebraic (F) := fp_positive (C := C) (1 : A)
  have moved : σ (fusionFPDim ℂ X : ℂ) ≠ (fusionFPDim ℂ X : ℂ) := by
    rw [eq]
    exact fp_ratio_moves mv
  have alg : IsIntegral ℤ (fusionFPDim ℂ X : ℂ) := by
    let := Module.Finite.of_basis (simpleBasis (C := C) ℂ)
    rw [← fusionFPCharacter_of]
    exact (IsIntegral.of_finite ℤ (GrothendieckRing.of X)).map
      (Complex.ofRealHom.comp (fusionFPCharacter ℂ)).toIntAlgHom
  have tp : IsTotallyPositiveAlgebraic (fusionFPDim ℂ X : ℂ) := eq.symm ▸ pos.div (fp_positive σ)
  have pol := golden_of_small_moved alg tp (fun τ => (fp_object_bound X τ).trans small) moved
  exact_mod_cast pol

end CatLib.Frobenius.Tower.OrbitDegree
