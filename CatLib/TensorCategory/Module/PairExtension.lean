/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:29:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DelignePairLift
public import CatLib.TensorCategory.Module.PairMonoidal
public import CatLib.TensorCategory.Module.DeligneEndMonoidal
public import CatLib.TensorCategory.Module.DualLinearAction

/-! # Extending the simultaneous action in EGNO 7.16.1

For each m, the functor sending (X,F) to F(X ⊙ m) is right exact and
linear in each argument. Lift these functors together to keep the
naturality in m. Monoidal descent then applies to the resulting family.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace PairEvaluation
open DeligneTensorProduct

attribute [local instance 2000] Abelian.toPreadditive
universe v u
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Abelian (DualModuleCategory C M k)] [Linear k (DualModuleCategory C M k)]
    [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local notation "P₀" => pure k C M

/-- Evaluation of the functor on pairs at each module object. -/
def orbit (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k] :
    M ⥤ C × DualModuleCategory C M k ⥤ M :=
  (pure k C M ⋙ (rightExactLinear k M M).ι).flip

/-- Freeze F. This is translation followed by the right exact functor F. -/
def leftSlice (m : M) (F : D) :
    Prod.sectL C F ⋙ (orbit k C M).obj m ≅ actionRight C m ⋙ F.unmop.obj.toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change (F.unmop.obj.toFunctor.map (f ⊵ₗ m) ≫ 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ F.unmop.obj.toFunctor.map (f ⊵ₗ m)
    simp)

/-- Freeze X. This is the evaluation action of the dual. -/
def rightSlice (m : M) (X : C) :
    Prod.sectR X D ⋙ (orbit k C M).obj m ≅ actionRight D (X ⊙ₗ m) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro F G f
    change (F.unmop.obj.toFunctor.map (𝟙 X ⊵ₗ m) ≫ f.unmop.hom.hom.app _) ≫ 𝟙 _ =
      𝟙 _ ≫ f.unmop.hom.hom.app (X ⊙ₗ m)
    rw [id_actionHomLeft, F.unmop.obj.toFunctor.map_id, Category.comp_id])

variable [LinearModuleCategory (DualModuleCategory C M k) M k]

theorem orbitBilinear (m : M) :
    rightExactBilinear k C D M ((orbit k C M).obj m) := by
  constructor
  · intro F
    let : PreservesFiniteColimits F.unmop.obj.toFunctor := F.unmop.property.1
    let : F.unmop.obj.toFunctor.Linear k := F.unmop.property.2
    exact ⟨preservesFiniteColimits_of_natIso (leftSlice m F).symm,
      Functor.linear_of_iso k (leftSlice m F).symm⟩
  · intro X
    exact ⟨preservesFiniteColimits_of_natIso (rightSlice (k := k) m X).symm,
      Functor.linear_of_iso k (rightSlice (k := k) m X).symm⟩

variable {E : Type*} [Category* E] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,u} k C (DualModuleCategory C M k) E)

/-- The joint action functor, initially without its tensorator. -/
def extension : E ⥤ RightExactLinearFunctor k M M :=
  (rightExactLinear k M M).lift (T.liftParam (orbit k C M) orbitBilinear).flip
    (T.liftParam_rex_flip (orbit k C M) orbitBilinear (fun P => ((P₀).obj P).property))

theorem extension_rex : EndFamily.Rex (extension T) :=
  T.liftParam_rex (orbit k C M) orbitBilinear

/-- The Deligne comparison is natural in all three variables. -/
def comparison : T.tensor.obj ⋙ extension T ≅ P₀ :=
  let e := (flipFunctor _ _ _).mapIso (T.liftParamIso (orbit k C M) orbitBilinear)
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ (e.app P))
    (fun f => ObjectProperty.hom_ext _ (e.hom.naturality f))

variable [MonoidalCategory E] [RigidCategory E] [MonoidalPreadditive E]
    [MonoidalLinear k E] [T.tensor.obj.Monoidal]

instance extension_monoidal : (extension T).Monoidal :=
  EndFamily.monoidalOfExterior T (extension T) (extension_rex T) P₀ (comparison T)

instance comparison_monoidal : (comparison T).hom.IsMonoidal :=
  EndFamily.monoidalOfExterior_isMonoidal T (extension T) (extension_rex T) P₀ (comparison T)

end PairEvaluation
end CatLib.DualModuleCategory
