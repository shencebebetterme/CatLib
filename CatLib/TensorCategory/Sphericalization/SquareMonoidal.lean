/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:22:39 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SquareEquivalence

/-! # The monoidal equivalence realizing the spherical cover as an equivariantization -/

@[expose] public section
noncomputable section
universe w
namespace CatLib.SphericalCover
open CategoryTheory MonoidalCategory FusionCenter CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoricalGroupAction.trivial
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : 𝟭 C ≅ doubleDual C) (hp : FourthDualTensorCompatible (fourthSquare p))
    (u : NormalizedLift (𝟙_ C) ((fourthSquare p).app (𝟙_ C))) (hu : u.1 = doubleDualUnit)
local notation "P" => SphericalCover (fourthSquare p)


omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem inv_eq_hom {X : C} (e : X ≅ X) (h : e.hom ≫ e.hom = 𝟙 X) : e.inv = e.hom :=
  (cancel_epi e.hom).mp (e.hom_inv_id.trans h.symm)

/-- The tensor comparison of the equivariantization equivalence is the identity on carriers. -/
def squareTensorIso (X Y : P) :
    letI := coverMonoidal hp u hu
    letI := squareMonoidalAction.{w} p hp u hu
    (squareFunctor.{w} p).obj X ⊗ (squareFunctor.{w} p).obj Y ≅ (squareFunctor.{w} p).obj (X ⊗ Y) := by
  letI := coverMonoidal hp u hu
  letI := squareMonoidalAction.{w} p hp u hu
  exact EquivariantObject.isoMk (Iso.refl _) fun g => by
    rcases eq_one_or_generator g with rfl | rfl
    · change (𝟙 _ ≫ (𝟙 X.obj ⊗ₘ 𝟙 Y.obj)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
    · change ((comparisonTensor p X.obj Y.obj).inv ≫ (involution p X ⊗ₘ involution p Y)) ≫ 𝟙 _ =
        𝟙 _ ≫ involution p (tensorObj hp X Y)
      rw [Category.comp_id, Category.id_comp, involution_tensor,
        inv_eq_hom _ (comparisonTensor_sq p hp X.obj Y.obj)]
      exact (comparisonTensor_natural p hp _ _).symm

/-- The respective equivariant units have identical action maps. -/
def squareUnitIso :
    letI := coverMonoidal hp u hu
    letI := squareMonoidalAction.{w} p hp u hu
    𝟙_ (EquivariantObject CoverGroup.{w} C) ≅ (squareFunctor.{w} p).obj (𝟙_ P) :=
  EquivariantObject.isoMk (Iso.refl _) fun g => by
    rcases eq_one_or_generator g with rfl | rfl
    · rfl
    · change (comparisonUnit p).inv ≫ 𝟙 _ = 𝟙 _ ≫ u.1.hom ≫ p.inv.app _
      rw [Category.comp_id, Category.id_comp, inv_eq_hom _ (comparisonUnit_sq p u hu), hu]
      rfl

/-- The equivalence to the equivariantization is strong monoidal and commutes strictly
with both forgetful functors on carriers and arrows. -/
@[instance_reducible] def squareFunctorMonoidal :
    letI := coverMonoidal hp u hu
    letI := squareMonoidalAction.{w} p hp u hu
    (squareFunctor.{w} p).Monoidal := by
  letI := coverMonoidal hp u hu
  letI := squareMonoidalAction.{w} p hp u hu
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := squareUnitIso.{w} p hp u hu
    μIso := squareTensorIso.{w} p hp u hu
    μIso_hom_natural_left := fun f Y => EquivariantObject.Hom.ext (by
      change (f.1 ⊗ₘ 𝟙 Y.obj) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ Y.obj
      simp)
    μIso_hom_natural_right := fun X f => EquivariantObject.Hom.ext (by
      change (𝟙 X.obj ⊗ₘ f.1) ≫ 𝟙 _ = 𝟙 _ ≫ X.obj ◁ f.1
      simp)
    associativity := fun X Y Z => EquivariantObject.Hom.ext (by
      change (𝟙 _ ⊗ₘ 𝟙 Z.obj) ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
        (α_ X.obj Y.obj Z.obj).hom ≫ (𝟙 X.obj ⊗ₘ 𝟙 _) ≫ 𝟙 _
      simp)
    left_unitality := fun X => EquivariantObject.Hom.ext (by
      change (λ_ X.obj).hom = (𝟙 _ ⊗ₘ 𝟙 X.obj) ≫ 𝟙 _ ≫ (λ_ X.obj).hom
      simp)
    right_unitality := fun X => EquivariantObject.Hom.ext (by
      change (ρ_ X.obj).hom = (𝟙 X.obj ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
      simp) }

end CatLib.SphericalCover
