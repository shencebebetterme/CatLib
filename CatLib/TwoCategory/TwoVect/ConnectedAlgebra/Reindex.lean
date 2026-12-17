/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:30:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor

/-! # Reindexing a Deligne product by tensor reversal

The tensor order on the second factor plays no role for the underlying
linear category. The comparison below specifies its behaviour on pure
pairs in both directions.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalOpposite Limits Functor
set_option backward.isDefEq.respectTransparency false
universe u v
attribute [local instance] MultifusionCategory.reverseTensor
variable {k : Type*} [Field k]
  {C : Type*} [Category* C] [MultifusionCategory k C]
  {P Q : Type u} [Category.{v} P] [Category.{v} Q] [Abelian P] [Abelian Q] [Linear k P] [Linear k Q]
  (S : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ P) (T : DeligneTensorProduct.{v,u} k C C Q)

/-- Identity on the unchanged variable. -/
def identityFactor : RightExactLinearFunctor k C C :=
  ⟨𝟭 C, inferInstanceAs (PreservesFiniteColimits (𝟭 C)), inferInstance⟩

/-- The equivalence to the reversed category as a linear functor. -/
def reverseFactor : RightExactLinearFunctor k C Cᴹᵒᵖ :=
  ⟨(mopEquiv C).functor, inferInstanceAs (PreservesFiniteColimits (mopEquiv C).functor),
    inferInstanceAs ((mopFunctor C).Linear k)⟩

/-- Its inverse, with the same linear structure. -/
def unreverseFactor : RightExactLinearFunctor k Cᴹᵒᵖ C :=
  ⟨(unmopEquiv C).functor, inferInstanceAs (PreservesFiniteColimits (unmopEquiv C).functor),
    inferInstanceAs ((unmopFunctor C).Linear k)⟩

/-- Underlying linear functor of the reindexing equivalence. -/
def removeReverse : RightExactLinearFunctor k P Q := S.mapFunctors T identityFactor unreverseFactor

/-- The comparison on tensor pairs. -/
def removeReverseIso : S.tensor.obj ⋙ (removeReverse S T).obj ≅
    (𝟭 C).prod (unmopEquiv C).functor ⋙ T.tensor.obj :=
  S.mapFunctorsIso T identityFactor unreverseFactor

/-- Forgetting the reversed tensor on the second factor gives an equivalence. -/
def removeReverseEquivalence : P ≌ Q := by
  let F := removeReverse S T
  let G := T.mapFunctors S identityFactor reverseFactor
  let a := S.removeReverseIso T
  let b := T.mapFunctorsIso S identityFactor reverseFactor
  refine CategoryTheory.Equivalence.mk F.obj G.obj (Iso.symm ?_) ?_
  · apply S.isoOfRestriction
      ⟨F.obj ⋙ G.obj, rightExactLinear_comp k P F.property G.property⟩
      ⟨𝟭 P, inferInstanceAs (PreservesFiniteColimits (𝟭 P)), inferInstance⟩
    exact isoWhiskerRight a G.obj ≪≫ isoWhiskerLeft ((𝟭 C).prod (unmopEquiv C).functor) b
  · apply T.isoOfRestriction
      ⟨G.obj ⋙ F.obj, rightExactLinear_comp k Q G.property F.property⟩
      ⟨𝟭 Q, inferInstanceAs (PreservesFiniteColimits (𝟭 Q)), inferInstance⟩
    exact isoWhiskerRight b F.obj ≪≫ isoWhiskerLeft ((𝟭 C).prod (mopEquiv C).functor) a

end CatLib.DeligneTensorProduct
