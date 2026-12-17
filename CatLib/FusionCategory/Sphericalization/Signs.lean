/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Fusion

/-! # The sign object and its action on the spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (isoMk uniform signScalar)
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

/-- Replace a normalized lift by its negative. -/
def opposite (A : Cover sd) : Cover sd := ⟨A.obj, A.lift.opposite⟩

def oppositeTwice (A : Cover sd) : opposite sd (opposite sd A) ≅ A :=
  isoMk (Iso.refl A.obj) (by
    change 𝟙 _ ≫ A.lift.1.hom = A.lift.opposite.opposite.1.hom ≫ (doubleDual C).map (𝟙 _)
    simp [NormalizedLift.opposite_hom])

/-- The negative lift of the tensor unit. -/
def signObject : Cover sd := opposite sd (𝟙_ (Cover sd))

/-- Tensoring by the sign object reverses the component of every lift. -/
def signObject_tensor (A : Cover sd) : signObject sd ⊗ A ≅ opposite sd A := by
  let U := 𝟙_ (Cover sd)
  have unitor : (λ_ A.obj).hom ≫ A.lift.1.hom =
      (U.lift.tensor (fourthDual_monoidal sd) A.lift).1.hom ≫ (doubleDual C).map (λ_ A.obj).hom :=
    (λ_ A).hom.2
  refine isoMk (λ_ A.obj) ?_
  change (λ_ A.obj).hom ≫ A.lift.opposite.1.hom =
    (U.lift.opposite.tensor (fourthDual_monoidal sd) A.lift).1.hom ≫ (doubleDual C).map (λ_ A.obj).hom
  change (λ_ A.obj).hom ≫ ((-1 : ℂ) • A.lift.1.hom) =
    ((((-1 : ℂ) • U.lift.1.hom) ⊗ₘ A.lift.1.hom) ≫ _) ≫ _
  have ht : ((((-1 : ℂ) • U.lift.1.hom) ⊗ₘ A.lift.1.hom) ≫ (doubleDualTensor U.obj A.obj).hom) =
      (-1 : ℂ) • (U.lift.tensor (fourthDual_monoidal sd) A.lift).1.hom := by
    change _ = (-1 : ℂ) • ((U.lift.1.hom ⊗ₘ A.lift.1.hom) ≫ _)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  rw [ht, Linear.smul_comp, Linear.comp_smul, unitor]

/-- The sign object is invertible of order two. -/
def signObject_square : signObject sd ⊗ signObject sd ≅ 𝟙_ (Cover sd) :=
  signObject_tensor sd _ ≪≫ oppositeTwice sd _

/-- Its spherical dimension is minus one. -/
theorem signObject_dimension : pivotalDimension ℂ (coverPivotal sd) (signObject sd) = -1 := by
  rw [coverPivotal_dimension]
  change FusionCenter.quantumDimensionLinear ℂ (𝟙_ C) ((-1 : ℂ) • (lift sd (𝟙_ C)).1.hom) = -1
  rw [map_smul, lift_unit]
  change (-1 : ℂ) * ((TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (leftQuantumTrace doubleDualUnit.hom)) = -1
  rw [leftQuantumTrace_doubleDualUnit, map_one, mul_one]

/-- Positive intertwiners are exactly morphisms of the two lifted objects. -/
def homPositive (A B : Cover sd) :
    (A ⟶ B) ≃ₗ[ℂ] (channelOperator A.lift B.lift).eigenspace 1 where
  toFun f := ⟨f.1, (mem_positive_channels A.lift B.lift f.1).mpr f.2⟩
  invFun f := ⟨f.1, (mem_positive_channels A.lift B.lift f.1).mp f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Negative intertwiners are exactly morphisms from the opposite lift. -/
def homNegative (A B : Cover sd) :
    (opposite sd A ⟶ B) ≃ₗ[ℂ] (channelOperator A.lift B.lift).eigenspace (-1) :=
  (homPositive sd (opposite sd A) B).trans (LinearEquiv.ofEq _ _ (by
    ext f
    simp only [Module.End.mem_eigenspace_iff, one_smul, neg_one_smul]
    change ((-1 : ℂ) • A.lift.1.hom) ≫ (doubleDual C).map f ≫ B.lift.1.inv = f ↔
      A.lift.1.hom ≫ (doubleDual C).map f ≫ B.lift.1.inv = -f
    simp [neg_eq_iff_eq_neg]))

/-- The chosen positive lift of a simple representative. -/
def positive (i : SimpleClass C) : Cover sd := ⟨i.rep, lift sd i.rep⟩

/-- The two sign multiplicities are actual tensor multiplicities in the cover. -/
theorem fusionMultiplicity_signs (i j l : SimpleClass C) :
    fusionMultiplicity ℂ (positive sd i) (positive sd j) (positive sd l) = signMultiplicity sd false i j l ∧
    fusionMultiplicity ℂ (positive sd i) (positive sd j) (opposite sd (positive sd l)) = signMultiplicity sd true i j l :=
  ⟨(homPositive sd (positive sd l) (positive sd i ⊗ positive sd j)).finrank_eq,
   (homNegative sd (positive sd l) (positive sd i ⊗ positive sd j)).finrank_eq⟩

/-- Multiplication coefficients after imposing the relation that the sign
object acts by minus one. -/
def signedCoefficient (i j l : SimpleClass C) : ℤ :=
  (signMultiplicity sd false i j l : ℤ) - signMultiplicity sd true i j l

/-- The signed coefficient has the original parity and absolute value bounded
by the original fusion coefficient, as in equation (2.8). -/
theorem signedCoefficient_bounds (i j l : SimpleClass C) :
    |signedCoefficient sd i j l| ≤ fusionMultiplicity ℂ i.rep j.rep l.rep ∧
    signedCoefficient sd i j l ≡ (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) [ZMOD 2] := by
  have h := signMultiplicity_add sd i j l
  rw [← h]
  simp only [signedCoefficient, Nat.cast_add]
  constructor
  · rw [abs_le]
    omega
  · rw [Int.modEq_iff_dvd]
    exact ⟨(signMultiplicity sd true i j l : ℤ), by ring⟩

end CatLib.SelfDualSphericalization
