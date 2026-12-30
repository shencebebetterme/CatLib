/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:19 +08:00
-/
module
/- Adapted from RankOneEvaluation. Copyright (c) 2026 Ce Shen. -/

public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.TensorCategory.Module.FunctorCokernel

/-! # Detecting module natural transformations at a generator

The actions need not be exact or linear. The acting category can be
arbitrary, and all object and morphism universes may differ.
-/

@[expose] public section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {A M : Type*} (W : Type*)
    [Category* A] [Category* M] [Category* W] [MonoidalCategory A]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [MonoidalLeftAction A W]

/-- A generator by finite sums detects transformations between right
exact module functors. -/
theorem faithful_evaluation_of_generator {X : M} (gen : GeneratesByFiniteSums X) :
    (evaluation k A W X).Faithful where
  map_injective {Y Z} {f g} h := by
    let : PreservesFiniteColimits Y.obj.toFunctor := Y.property.1
    let : Y.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ Y.property.1
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact TensorPresentation.natTrans_ext X gen h

/-- A separator suffices in a Hom-finite source. -/
theorem faithful_evaluation [∀ X Y : M, FiniteDimensional k (X ⟶ Y)]
    {X : M} (sep : IsSeparator X) : (evaluation k A W X).Faithful :=
  faithful_evaluation_of_generator k W
    (fun m => ⟨_, _, FiniteRightAdjoint.epi_basisDesc k X m sep⟩)

end CatLib.RightExactModuleFunctor
