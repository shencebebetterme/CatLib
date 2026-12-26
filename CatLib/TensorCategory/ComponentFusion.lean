/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.ComponentCategory

@[expose] public section
open CatLib
/-! # Diagonal components of multifusion categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- Duals in `C` are duals in a diagonal component: an exact pairing in `C` of two objects of
the component is an exact pairing in the component, with coevaluation `U ⟶ 𝟙_ C ⟶ X ⊗ Y` and
evaluation `Y ⊗ X ⟶ 𝟙_ C ⟶ U`. -/
@[instance_reducible]
def componentExactPairing (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X.obj Y.obj] : ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk (R.i ≫ η_ X.obj Y.obj)
  evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj ≫ R.r)
  coevaluation_evaluation' := by
    apply ObjectProperty.hom_ext
    change Y.obj ◁ (R.i ≫ η_ X.obj Y.obj) ≫ (α_ Y.obj X.obj Y.obj).inv ≫
        (ε_ X.obj Y.obj ≫ R.r) ▷ Y.obj =
      (Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom) ≫ (λ_ Y.obj).inv ≫ R.r ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation_assoc]
  evaluation_coevaluation' := by
    apply ObjectProperty.hom_ext
    change (R.i ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
        X.obj ◁ (ε_ X.obj Y.obj ≫ R.r) =
      (R.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ (ρ_ X.obj).inv ≫ X.obj ◁ R.r
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation_assoc]

/-- A diagonal component of a rigid monoidal category is rigid: the duals of an object of the
component, taken in `C`, lie in the component and are its duals there. -/
@[instance_reducible]
def componentRigidCategory [RigidCategory C] :
    RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩
      exact := componentExactPairing R X
        ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩ }
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, componentSubcategory_of_exactPairing_right (ᘁX.obj) X.obj X.property⟩
      exact := componentExactPairing R
        ⟨ᘁX.obj, componentSubcategory_of_exactPairing_right (ᘁX.obj) X.obj X.property⟩ X }

end Rigid

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {U : C} (R : Retract U (𝟙_ C))

/-- The tensor product of a diagonal component is additive in each variable when that of the
ambient category is. -/
instance component_monoidalPreadditive [MonoidalPreadditive C] :
    MonoidalPreadditive (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  whiskerLeft_zero := ObjectProperty.hom_ext _ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := ObjectProperty.hom_ext _ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  add_whiskerRight f g :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

/-- The tensor product of a diagonal component is linear in each variable when that of the
ambient category is. -/
instance component_monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] :
    MonoidalLinear k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  whiskerLeft_smul X _ _ r f :=
    ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul X.obj r f.hom)
  smul_whiskerRight r _ _ f X :=
    ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight r f.hom X.obj)

end Linear

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- A diagonal component of a multifusion category is a multifusion category. -/
theorem isMultifusion_component [h : AdmitsMultifusion k C] :
    AdmitsMultifusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have h1 := SemisimpleAbelian.isFiniteAbelian_fullSubcategory k
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i))
  have h2 := SemisimpleAbelian.isSemisimple_fullSubcategory k
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i))
  have hadd : MonoidalPreadditive C := h.additive
  have hlin : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  obtain ⟨hr⟩ := h.rigid
  exact (AdmitsLocallyFinite.multitensor (k := k)
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    inferInstance ⟨componentRigidCategory R⟩ inferInstance inferInstance).multifusion
    (AdmitsFiniteAbelian.finite_simples (k := k)) h2

/-- The diagonal component of a simple direct summand of the unit object of a multifusion
category over an algebraically closed field is a fusion category. -/
theorem isFusion_component [IsAlgClosed k] [AdmitsMultifusion k C] (hU : Simple U) :
    AdmitsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  (isMultifusion_component k R).fusion
    (SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory k _
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (AdmitsLocallyFinite.bijective_algebraMap_end k U))

end Fusion

end CatLib.TensorCategory
