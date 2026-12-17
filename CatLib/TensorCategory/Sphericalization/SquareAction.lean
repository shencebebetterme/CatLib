/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:17:07 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalCoverMonoidal

/-! # The involutive tensor comparison in the spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCover
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : 𝟭 C ≅ doubleDual C) (hp : FourthDualTensorCompatible (fourthSquare p))
    (u : NormalizedLift (𝟙_ C) ((fourthSquare p).app (𝟙_ C))) (hu : u.1 = doubleDualUnit)
local notation "P" => SphericalCover (fourthSquare p)

/-- The chosen comparison lifts each object with involution equal to the identity. -/
def comparisonLift (X : C) : P := ⟨X, p.app X, (fourthSquare_hom p X).symm⟩

@[simp] theorem involution_comparisonLift (X : C) : involution p (comparisonLift p X) = 𝟙 X :=
  p.hom_inv_id_app X

/-- The defect of monoidality of the comparison with the double dual. -/
def comparisonTensor (X Y : C) : X ⊗ Y ≅ X ⊗ Y :=
  ((p.app X ⊗ᵢ p.app Y) ≪≫ doubleDualTensor X Y) ≪≫ (p.app (X ⊗ Y)).symm

/-- The defect at the unit. -/
def comparisonUnit : 𝟙_ C ≅ 𝟙_ C := doubleDualUnit ≪≫ (p.app (𝟙_ C)).symm

include hp in
theorem comparisonTensor_sq (X Y : C) :
    (comparisonTensor p X Y).hom ≫ (comparisonTensor p X Y).hom = 𝟙 _ :=
  involution_sq p (tensorObj hp (comparisonLift p X) (comparisonLift p Y))

include hu in
theorem comparisonUnit_sq : (comparisonUnit p).hom ≫ (comparisonUnit p).hom = 𝟙 _ := by
  have h := involution_sq p (⟨𝟙_ C, u⟩ : P)
  simpa only [involution, comparisonUnit, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, hu] using h

theorem involution_tensor (X Y : P) :
    involution p (tensorObj hp X Y) =
      (involution p X ⊗ₘ involution p Y) ≫ (comparisonTensor p X.obj Y.obj).hom := by
  change ((X.lift.1.hom ⊗ₘ Y.lift.1.hom) ≫ _) ≫ _ = _
  simp only [comparisonTensor, Iso.trans_hom, tensorIso_hom, Category.assoc, tensorHom_comp_tensorHom_assoc,
    involution_lift, Iso.app_hom]
  rfl

include hp in
@[reassoc] theorem comparisonTensor_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (comparisonTensor p X' Y').hom = (comparisonTensor p X Y).hom ≫ (f ⊗ₘ g) := by
  let a : comparisonLift p X ⟶ comparisonLift p X' := ⟨f, p.hom.naturality f⟩
  let b : comparisonLift p Y ⟶ comparisonLift p Y' := ⟨g, p.hom.naturality g⟩
  let t := tensorMap hp a b
  exact (hom_iff p t.1).mp t.2

/-- The generator of the order-two action is the identity functor equipped with
the tensor structure transported from the double dual. -/
@[instance_reducible] def generatorMonoidal : (𝟭 C).Monoidal := by
  letI := coverMonoidal hp u hu
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := comparisonUnit p
    μIso := comparisonTensor p
    μIso_hom_natural_left := fun f Y => by
      simpa only [Functor.id_obj, Functor.id_map, tensorHom_id] using comparisonTensor_natural p hp f (𝟙 Y)
    μIso_hom_natural_right := fun X f => by
      simpa only [Functor.id_obj, Functor.id_map, id_tensorHom] using comparisonTensor_natural p hp (𝟙 X) f
    associativity := by
      intro X Y Z
      let A := comparisonLift p X
      let B := comparisonLift p Y
      let D := comparisonLift p Z
      have e := (hom_iff p ((α_ A B D).hom).1).mp ((α_ A B D).hom).2
      change (α_ X Y Z).hom ≫ involution p (tensorObj hp A (tensorObj hp B D)) =
        involution p (tensorObj hp (tensorObj hp A B) D) ≫ (α_ X Y Z).hom at e
      simp only [involution_tensor, A, B, D, involution_comparisonLift, Category.assoc] at e
      dsimp only [comparisonLift, tensorObj] at e
      simpa using e.symm
    left_unitality := by
      intro X
      let A := comparisonLift p X
      have e := (hom_iff p ((λ_ A).hom).1).mp ((λ_ A).hom).2
      change (λ_ X).hom ≫ involution p A =
        involution p (tensorObj hp ⟨𝟙_ C,u⟩ A) ≫ (λ_ X).hom at e
      have unit : involution p (⟨𝟙_ C,u⟩ : P) = (comparisonUnit p).hom := by
        simp only [involution, comparisonUnit, Iso.trans_hom, Iso.symm_hom, hu]; rfl
      simp only [involution_tensor, unit, A, involution_comparisonLift, Category.comp_id, Category.assoc] at e
      dsimp only [comparisonLift] at e
      simpa using e
    right_unitality := by
      intro X
      let A := comparisonLift p X
      have e := (hom_iff p ((ρ_ A).hom).1).mp ((ρ_ A).hom).2
      change (ρ_ X).hom ≫ involution p A =
        involution p (tensorObj hp A ⟨𝟙_ C,u⟩) ≫ (ρ_ X).hom at e
      have unit : involution p (⟨𝟙_ C,u⟩ : P) = (comparisonUnit p).hom := by
        simp only [involution, comparisonUnit, Iso.trans_hom, Iso.symm_hom, hu]; rfl
      simp only [involution_tensor, unit, A, involution_comparisonLift, Category.comp_id, Category.assoc] at e
      dsimp only [comparisonLift] at e
      simpa using e }

end CatLib.SphericalCover
