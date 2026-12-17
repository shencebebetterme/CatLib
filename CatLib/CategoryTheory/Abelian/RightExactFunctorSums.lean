/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:34:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RightExactMonoidal
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Finite sums and small morphism spaces of right exact linear functors

Finite colimits of such functors are computed pointwise. On an essentially
small source, the components on a small model already determine every
natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactLinearFunctor
open CategoryTheory Limits

universe u v
variable (k : Type*) [Field k] {C : Type*} {D : Type*} [Category* C] [Category.{v} D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]

/-- Finite colimits of right exact linear functors remain right exact and linear. -/
theorem colimit_mem {J : Type} [SmallCategory J] [FinCategory J]
    (K : J ⥤ RightExactLinearFunctor k C D) :
    rightExactLinear k C D (colimit (K ⋙ (rightExactLinear k C D).ι)) := by
  let E := K ⋙ (rightExactLinear k C D).ι
  have pointwise (j : J) : PreservesFiniteColimits (E.obj j) := (K.obj j).property.1
  have : PreservesFiniteColimits E.flip := preservesFiniteColimits_of_evaluation _ pointwise
  refine ⟨preservesFiniteColimits_of_natIso (colimitIsoFlipCompColim E).symm, ?_⟩
  change (colimit E).Linear k
  constructor
  intro X Y f r
  apply colimit_obj_ext
  intro j
  have : (E.obj j).Linear k := (K.obj j).property.2
  rw [← (colimit.ι E j).naturality, Linear.comp_smul, ← (colimit.ι E j).naturality,
    Functor.map_smul, Linear.smul_comp]

instance createsFiniteColimitsOfShape {J : Type} [SmallCategory J] [FinCategory J] :
    CreatesColimitsOfShape J (rightExactLinear k C D).ι where
  CreatesColimit {K} := createsColimitOfFullyFaithfulOfIso
    (⟨_, colimit_mem k K⟩ : RightExactLinearFunctor k C D) (Iso.refl _)

instance : HasFiniteColimits (RightExactLinearFunctor k C D) where
  out _ _ _ := ⟨fun K => hasColimit_of_created K (rightExactLinear k C D).ι⟩

instance : HasFiniteBiproducts (RightExactLinearFunctor k C D) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- Whiskering with a small model is faithful and has small natural-transformation spaces. -/
theorem locallySmall [EssentiallySmall.{v} C] : LocallySmall.{v} (RightExactLinearFunctor k C D) := by
  let e := equivSmallModel.{v} C
  let W := (Functor.whiskeringLeft _ _ D).obj e.inverse
  let : W.Faithful := inferInstanceAs ((Functor.whiskeringLeft _ _ D).obj e.inverse).Faithful
  exact locallySmall_of_faithful ((rightExactLinear k C D).ι ⋙ W)

end CatLib.RightExactLinearFunctor
