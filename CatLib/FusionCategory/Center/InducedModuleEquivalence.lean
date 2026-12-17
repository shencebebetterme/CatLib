/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:45:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedModuleTensor
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-! # The tensor equivalence for the canonical center algebra

If every counit `U I(X) → X` splits, the tensor comparison of central
induction can be checked on objects `U(Z)`. On such objects it is the
projection formula for a free `I(𝟙)`-module. See EGNO, *Tensor Categories*,
Lemma 8.12.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory (Center C)]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "H" => TensorFunctor.unitInternalHom a
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "K" => inducedModules a

/-- The projection formula `Z ⊗ I(Y) ≅ I(UZ ⊗ Y)` transposes `UZ ◁ ε_Y`. -/
@[reassoc] theorem inducedLineator_counit (Z : Center C) (Y : C) :
    (ModuleInternalHom.lineator (H) Z Y).hom.f ≫ a.counit.app (Z.1 ⊗ Y) = Z.1 ◁ a.counit.app Y := by
  have t := ModuleInternalHom.lineator_eval (H) Z Y
  simp only [TensorFunctor.unitInternalHom_eval] at t
  apply (cancel_epi (ρ_ (Z.1 ⊗ (I.obj Y).1)).hom).mp
  change (ModuleInternalHom.lineator (H) Z Y).hom.f ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ _ = _ at t
  erw [rightUnitor_naturality_assoc] at t
  refine t.trans ?_
  change (𝟙 _ ▷ (𝟙_ C) ≫ (α_ _ _ _).hom) ≫ Z.1 ◁ ((ρ_ _).hom ≫ _) = _
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_comp]
  monoidal

/-- The projection formula in adjoint form is `μ_{UZ,Y} ∘ (η_Z ⊗ id)`. -/
theorem inducedLineator_hom (Z : Center C) (Y : C) :
    a.unit.app Z ▷ I.obj Y ≫ inductionTensorator a Z.1 Y = (ModuleInternalHom.lineator (H) Z Y).hom := by
  apply (a.homEquiv _ _).symm.injective
  change ((a.unit.app Z).f ▷ (I.obj Y).1 ≫ _) ≫ a.counit.app _ = _ ≫ a.counit.app _
  erw [Category.assoc, inductionTensorator_counit, inducedLineator_counit, MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc, a.left_triangle_components Z, id_whiskerRight, Category.id_comp]
  rfl

/-- The free module `Z ⊗ I(𝟙)` identifies with `I(UZ)` by the projection formula. -/
def freeInducedModuleIso (Z : Center C) : (rightModuleMonad (L).X).free.obj Z ≅ (K).obj Z.1 :=
  (actionLeft (RightModules (L).X) Z).mapIso (ModuleInternalHom.comparisonGeneratorIso (H)).symm ≪≫
    ModuleInternalHom.comparisonLineator (H) Z (𝟙_ C) ≪≫ (K).mapIso (ρ_ Z.1)

/-- Under free induction, the comparison on the generators is the adjunction unit `Z → I(UZ)`. -/
theorem freeInducedModuleIso_unit (Z : Center C) :
    (rightModuleMonad (L).X).η.app Z ≫ (freeInducedModuleIso a Z).hom.f = a.unit.app Z := by
  apply (a.homEquiv _ _).symm.injective
  change (((ρ_ Z).inv ≫ Z ◁ MonObj.one (X := (L).X)) ≫
      (𝟙 Z ⊗ₘ 𝟙 (L).X) ≫ (ModuleInternalHom.lineator (H) Z (𝟙_ C)).hom ≫ I.map (ρ_ Z.1).hom).f ≫
        a.counit.app _ = (a.unit.app Z).f ≫ a.counit.app _
  simp only [id_tensorHom_id, Category.id_comp, Center.comp_f, Category.assoc]
  erw [a.counit.naturality, inducedLineator_counit_assoc, a.left_triangle_components Z]
  rw [Center.rightUnitor_inv_f]
  change (ρ_ Z.1).inv ≫ Z.1 ◁ (MonObj.one (X := (L).X)).f ≫ Z.1 ◁ a.counit.app (𝟙_ C) ≫ (ρ_ Z.1).hom = _
  erw [← whiskerLeft_comp_assoc, inducedUnit_one_counit]
  change (ρ_ Z.1).inv ≫ Z.1 ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Z.1).hom = 𝟙 Z.1
  simp

section Negative
variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (L).X := inducedUnit_commutative_reverse a
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra a)))

/-- On free objects the balanced tensor comparison is the projection formula
`Z ⊙ I(Y) ≅ I(UZ ⊗ Y)` conjugated by the free-module tensor isomorphism. -/
theorem isIso_inducedModulesTensorator_free (Z : Center C) (Y : C) :
    IsIso (inducedModulesTensorator a Z.1 Y) := by
  let g := freeInducedModuleIso a Z
  let T := (K).obj Y
  let e := RightModules.freeTensorIso (L).X Z T ≪≫ whiskerRightIso g T
  have fac : e.hom ≫ inducedModulesTensorator a Z.1 Y = (ModuleInternalHom.comparisonLineator (H) Z Y).hom := by
    apply Monad.Algebra.Hom.ext
    change ((RightModules.freeTensorIso (L).X Z T).hom.f ≫ (U).map (g.hom ▷ T)) ≫ _ = _
    rw [RightModules.freeTensorIso_hom]
    simp only [Category.assoc]
    have w := μ_natural_left_assoc (U) g.hom T (inducedModulesTensorator a Z.1 Y).f
    simp only [RightModules.forget_tensorator] at w
    erw [← w, quotient_inducedModulesTensorator, ← comp_whiskerRight_assoc, freeInducedModuleIso_unit,
      inducedLineator_hom]
    rfl
  rw [← Iso.eq_inv_comp] at fac
  rw [fac]
  infer_instance

/-- If the induction counits split, the functor `V ↦ I(V)` into right
`I(𝟙)`-modules is strong monoidal for the negative product. -/
@[instance_reducible] def inducedModulesMonoidal [∀ X, IsSplitEpi (a.counit.app X)] : (K).Monoidal := by
  letI := inducedModulesLaxMonoidal a
  letI : IsIso (ε (K)) := (ModuleInternalHom.comparisonGeneratorIso (H)).isIso_inv
  letI (X Y : C) : IsIso (μ (K) X Y) := by
    let t : (K) ⋙ tensorRight ((K).obj Y) ⟶ tensorRight Y ⋙ (K) := {
      app W := μ (K) W Y
      naturality _ _ f := μ_natural_left (K) f Y }
    let r : Retract X (I.obj X).1 := ⟨section_ (a.counit.app X), a.counit.app X, IsSplitEpi.id _⟩
    exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) (t.retractArrowApp r)
      (isIso_inducedModulesTensorator_free a (I.obj X) Y)
  exact Functor.Monoidal.ofLaxMonoidal _

end Negative

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B] [FusionCategory k B]
attribute [local instance] centerRigid

/-- The canonical module equivalence is a tensor equivalence
`B ≃ (Z(B)_{I(𝟙)}, ⊗₋)` via `V ↦ I(V)`. -/
@[instance_reducible] def canonicalAlgebraModulesMonoidal :
    letI := RightModules.negativeMonoidal (canonicalAlgebra k B).X
    (canonicalAlgebraModules k B).toFunctor.Monoidal := by
  let i := FusionCategory.centralInductionAdjunction k B
  letI := RightModules.negativeMonoidal (canonicalAlgebra k B).X
  letI := inducedModulesMonoidal i
  exact Functor.Monoidal.transport (inducedModulesIso i)
end Fusion
end CatLib.FusionCenter
