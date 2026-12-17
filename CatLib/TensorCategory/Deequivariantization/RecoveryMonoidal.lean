/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:47:58 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RecoveryTensor
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-! # Tensor equivalence with modules over the regular function algebra

The projection formula identifies the tensor comparison on `U(Z)` with
the canonical free-module comparison. Every object retracts from `U(Ind X)`,
so the comparison is invertible everywhere. This proves monoidality for
the relative tensor product determined by the regular central algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction CentralMonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] forgetAction

variable (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C]
  [MonoidalCategory C] [MonoidalGroupAction G C]
  [Finite G] [Abelian C] [RigidCategory C] [MonoidalPreadditive C]

local notation "I" => induction G C
local notation "E" => EquivariantObject G C
local notation "adj" => coinductionAdjunction G C
local notation "H" => TensorFunctor.unitInternalHom (adj)
local notation "L" => regularAlgebra G C
local notation "K" => inducedModules G C

omit [MonoidalPreadditive C] in
/-- The projection formula `Z ⊗ I(Y) ≅ I(UZ ⊗ Y)` transposes `UZ ◁ ε_Y`. -/
@[reassoc] theorem inducedLineator_counit (Z : E) (Y : C) :
    (ModuleInternalHom.lineator (H) Z Y).hom.hom ≫ (adj).counit.app (Z.obj ⊗ Y) = Z.obj ◁ (adj).counit.app Y := by
  have t := ModuleInternalHom.lineator_eval (H) Z Y
  simp only [TensorFunctor.unitInternalHom_eval] at t
  apply (cancel_epi (ρ_ (Z.obj ⊗ ((I).obj Y).obj)).hom).mp
  change (ModuleInternalHom.lineator (H) Z Y).hom.hom ▷ (𝟙_ C) ≫ (ρ_ _).hom ≫ _ = _ at t
  erw [rightUnitor_naturality_assoc] at t
  refine t.trans ?_
  change (𝟙 _ ▷ (𝟙_ C) ≫ (α_ _ _ _).hom) ≫ Z.obj ◁ ((ρ_ _).hom ≫ _) = _
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_comp]
  monoidal

omit [MonoidalPreadditive C] in
/-- The projection formula in adjoint form is `μ_{UZ,Y} ∘ (η_Z ⊗ id)`. -/
theorem inducedLineator_hom (Z : E) (Y : C) :
    (adj).unit.app Z ▷ (I).obj Y ≫ inductionTensorator G C Z.obj Y = (ModuleInternalHom.lineator (H) Z Y).hom := by
  apply ((adj).homEquiv _ _).symm.injective
  rw [coinduction_homEquiv_symm, coinduction_homEquiv_symm, comp_hom, whiskerRight_hom]
  erw [Category.assoc, inductionTensorator_counit, inducedLineator_counit, MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc, (adj).left_triangle_components Z, id_whiskerRight, Category.id_comp]
  rfl

/-- The free module `Z ⊗ I(𝟙)` identifies with `I(UZ)` by the projection formula. -/
def freeInducedModuleIso (Z : E) : (rightModuleMonad (L).X).free.obj Z ≅ (K).obj Z.obj :=
  (actionLeft (RightModules (L).X) Z).mapIso (ModuleInternalHom.comparisonGeneratorIso (H)).symm ≪≫
    ModuleInternalHom.comparisonLineator (H) Z (𝟙_ C) ≪≫ (K).mapIso (ρ_ Z.obj)

omit [MonoidalPreadditive C] in
/-- Under free induction, the comparison on the generators is the adjunction unit `Z → I(UZ)`. -/
theorem freeInducedModuleIso_unit (Z : E) :
    (rightModuleMonad (L).X).η.app Z ≫ (freeInducedModuleIso G C Z).hom.f = (adj).unit.app Z := by
  apply ((adj).homEquiv _ _).symm.injective
  change (((ρ_ Z).inv ≫ Z ◁ MonObj.one (X := (L).X)) ≫
      (𝟙 Z ⊗ₘ 𝟙 (L).X) ≫ (ModuleInternalHom.lineator (H) Z (𝟙_ C)).hom ≫ (I).map (ρ_ Z.obj).hom).hom ≫
        (adj).counit.app _ = ((adj).unit.app Z).hom ≫ (adj).counit.app _
  simp only [id_tensorHom_id, Category.id_comp, comp_hom, Category.assoc]
  erw [(adj).counit.naturality, inducedLineator_counit_assoc, (adj).left_triangle_components Z]
  rw [whiskerLeft_hom]
  change (ρ_ Z.obj).inv ≫ Z.obj ◁ (MonObj.one (X := (L).X)).hom ≫ Z.obj ◁ (adj).counit.app (𝟙_ C) ≫ (ρ_ Z.obj).hom = _
  erw [← whiskerLeft_comp_assoc, inducedUnit_one_counit]
  change (ρ_ Z.obj).inv ≫ Z.obj ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Z.obj).hom = 𝟙 Z.obj
  simp

local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra (adj))))

/-- On free objects the balanced tensor comparison is the projection formula
`Z ⊙ I(Y) ≅ I(UZ ⊗ Y)` conjugated by the free-module tensor isomorphism. -/
theorem isIso_inducedModulesTensorator_free (Z : E) (Y : C) :
    IsIso (inducedModulesTensorator G C Z.obj Y) := by
  let g := freeInducedModuleIso G C Z
  let T := (K).obj Y
  let e := CentralMonObj.freeTensorIso (L).X Z T ≪≫ whiskerRightIso g T
  have fac : e.hom ≫ inducedModulesTensorator G C Z.obj Y = (ModuleInternalHom.comparisonLineator (H) Z Y).hom := by
    apply Monad.Algebra.Hom.ext
    change ((CentralMonObj.freeTensorIso (L).X Z T).hom.f ≫ (U).map (g.hom ▷ T)) ≫ _ = _
    rw [CentralMonObj.freeTensorIso_hom]
    simp only [Category.assoc]
    have w := μ_natural_left_assoc (U) g.hom T (inducedModulesTensorator G C Z.obj Y).f
    simp only [CentralMonObj.forget_tensorator] at w
    erw [← w, quotient_inducedModulesTensorator, ← comp_whiskerRight_assoc, freeInducedModuleIso_unit,
      inducedLineator_hom]
    rfl
  rw [← Iso.eq_inv_comp] at fac
  rw [fac]
  infer_instance

/-- Since the induction counits split, the functor `V ↦ I(V)` into right
`I(𝟙)`-modules is strong monoidal for the central product. -/
@[instance_reducible] def inducedModulesMonoidal : (K).Monoidal := by
  letI := inducedModulesLaxMonoidal G C
  letI : IsIso (ε (K)) := (ModuleInternalHom.comparisonGeneratorIso (H)).isIso_inv
  letI (X Y : C) : IsIso (μ (K) X Y) := by
    let t : (K) ⋙ tensorRight ((K).obj Y) ⟶ tensorRight Y ⋙ (K) := {
      app W := μ (K) W Y
      naturality _ _ f := μ_natural_left (K) f Y }
    let r : Retract X ((I).obj X).obj := ⟨section_ ((adj).counit.app X), (adj).counit.app X, IsSplitEpi.id _⟩
    exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) (t.retractArrowApp r)
      (isIso_inducedModulesTensorator_free G C ((I).obj X) Y)
  exact Functor.Monoidal.ofLaxMonoidal _

/-- De-equivariantizing `Cᴳ` by the function algebra recovers `C` as a tensor category.
The comparison identifies `Ind(X) ⊗_{Ind(𝟙)} Ind(Y)` with `Ind(X ⊗ Y)`. -/
scoped instance recoveryMonoidal : (recovery G C).functor.Monoidal := by
  letI := inducedModulesMonoidal G C
  exact Functor.Monoidal.transport (inducedModulesIso G C)

end CatLib.EquivariantObject
