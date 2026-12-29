/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:57 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.Sphericalization.SignedUnitColumn
public import CatLib.FusionCategory.Sphericalization.SignedSymmetries
public import CatLib.FusionCategory.Sphericalization.DimensionFieldLift

/-! # The indicator class of the signed quotient

In the notation of Palcoux, *Grothendieck rings of rank 5*, §5.2, the
coefficient on a chosen simple lift is its indicator. Both the reciprocal
codegree and the normalized evaluation belong to the dimension field.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "H" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "hs" => coverPivotal_spherical C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "E" => f (e)

/-- The integral second indicator on each chosen positive lift. -/
def signedIndicatorCoefficient (i : I) : ℤ :=
  let a := secondIndicator (P) (positiveClass C i).rep
  if a = 1 then 1 else if a = -1 then -1 else 0

theorem signedIndicatorCoefficient_val (i : I) :
    (signedIndicatorCoefficient C i:ℂ) = secondIndicator (P) (positiveClass C i).rep := by
  rcases secondIndicator_simple (P) (positiveClass C i).rep with h | h | h <;>
    norm_num [signedIndicatorCoefficient, h]

theorem signedIndicatorCoefficient_unit : signedIndicatorCoefficient C u = 1 := by
  apply Int.cast_injective (α:=ℂ)
  rw [signedIndicatorCoefficient_val, positiveClass_unit,
    secondIndicator_iso (P) (fusionUnitClassRepIso ℂ), secondIndicator_unit, Int.cast_one]

/-- The class with integral signed indicator coordinates. -/
def signedIndicatorClass : R := ∑ i : I, signedIndicatorCoefficient C i • (B) i

theorem signedIndicatorClass_repr (i : I) :
    (B).repr (signedIndicatorClass C) i = signedIndicatorCoefficient C i := by
  simp only [signedIndicatorClass, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem signedIndicatorClass_eval (χ : H) :
    χ (signedIndicatorClass C) = ∑ i : I, (signedIndicatorCoefficient C i:ℂ) * χ ((B) i) := by
  simp only [signedIndicatorClass, map_sum, zsmul_eq_mul, map_mul, map_intCast]

variable [Fintype (SimpleClass (Cover C))]

/-- Reciprocal of the dimension character's codegree in the signed quotient. -/
def signedReciprocal : K := ⟨(E)⁻¹, (K).inv_mem (signedQuotientCodegree_mem C (e))⟩

theorem signedReciprocal_val : (signedReciprocal C : ℂ) = (E)⁻¹ := rfl

/-- Indicator class evaluated at the dimension character and divided by its codegree. -/
def signedIndicatorWeight : K :=
  ⟨e (signedIndicatorClass C) / E, by
    apply (K).div_mem _ (signedQuotientCodegree_mem C (e))
    rw [signedIndicatorClass_eval]
    apply (K).sum_mem
    intro i _
    rw [signedDimensionCharacter_apply]
    exact (K).mul_mem ((K).intCast_mem _) (subset_adjoin ℚ _ ⟨i, rfl⟩)⟩

theorem signedIndicatorWeight_val :
    (signedIndicatorWeight C : ℂ) = e (signedIndicatorClass C) / E := rfl

end CatLib.IntrinsicSphericalization
