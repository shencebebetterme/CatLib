/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:47:58 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RecoveryTensor
public import CatLib.TensorCategory.ExactSequence.Central.TensorComparison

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
    (ModuleInternalHom.lineator (H) Z Y).hom.hom ≫ (adj).counit.app (Z.obj ⊗ Y) = Z.obj ◁ (adj).counit.app Y :=
  (TensorFunctor.lineator_counit (adj) Z Y).trans (Category.id_comp _)

omit [MonoidalPreadditive C] in
/-- The projection formula in adjoint form is `μ_{UZ,Y} ∘ (η_Z ⊗ id)`. -/
theorem inducedLineator_hom (Z : E) (Y : C) :
    (adj).unit.app Z ▷ (I).obj Y ≫ inductionTensorator G C Z.obj Y = (ModuleInternalHom.lineator (H) Z Y).hom :=
  TensorFunctor.productMap_lineator (adj) Z Y

/-- The free module `Z ⊗ I(𝟙)` identifies with `I(UZ)` by the projection formula. -/
def freeInducedModuleIso (Z : E) : (rightModuleMonad (L).X).free.obj Z ≅ (K).obj Z.obj :=
  TensorFunctor.freeIso (adj) Z

omit [MonoidalPreadditive C] in
/-- Under free induction, the comparison on the generators is the adjunction unit `Z → I(UZ)`. -/
theorem freeInducedModuleIso_unit (Z : E) :
    (rightModuleMonad (L).X).η.app Z ≫ (freeInducedModuleIso G C Z).hom.f = (adj).unit.app Z :=
  TensorFunctor.freeIso_unit (adj) Z

local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra (adj))))

/-- On free objects the balanced tensor comparison is the projection formula
`Z ⊙ I(Y) ≅ I(UZ ⊗ Y)` conjugated by the free-module tensor isomorphism. -/
theorem isIso_inducedModulesTensorator_free (Z : E) (Y : C) :
    IsIso (inducedModulesTensorator G C Z.obj Y) := by
  refine TensorFunctor.isIso_tensorator_of_quotient (adj) Z Y _ ?_ ?_
  · rw [CentralMonObj.forget_tensorator]
    have h := ((U).mapIso (CentralMonObj.freeTensorIso (L).X Z ((K).obj Y))).isIso_hom
    change IsIso (CentralMonObj.freeTensorIso (L).X Z ((K).obj Y)).hom.f at h
    rw [CentralMonObj.freeTensorIso_hom] at h
    exact h
  · rw [CentralMonObj.forget_tensorator]
    exact quotient_inducedModulesTensorator G C _ Y

/-- Since the induction counits split, the functor `V ↦ I(V)` into right
`I(𝟙)`-modules is strong monoidal for the central product. -/
@[instance_reducible] def inducedModulesMonoidal : (K).Monoidal := by
  letI : (TensorFunctor.modules (adj)).LaxMonoidal := inducedModulesLaxMonoidal G C
  letI : IsIso (ε (TensorFunctor.modules (adj))) := (ModuleInternalHom.comparisonGeneratorIso (H)).isIso_inv
  exact TensorFunctor.monoidalOfSplitCounit (adj) (isIso_inducedModulesTensorator_free G C)

/-- De-equivariantizing `Cᴳ` by the function algebra recovers `C` as a tensor category.
The comparison identifies `Ind(X) ⊗_{Ind(𝟙)} Ind(Y)` with `Ind(X ⊗ Y)`. -/
scoped instance recoveryMonoidal : (recovery G C).functor.Monoidal := by
  letI := inducedModulesMonoidal G C
  exact Functor.Monoidal.transport (inducedModulesIso G C)

end CatLib.EquivariantObject
