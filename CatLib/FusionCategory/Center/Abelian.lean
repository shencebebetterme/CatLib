/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Colimits

public import CatLib.CategoryTheory.Abelian.ConservativeFunctor
public import Mathlib.CategoryTheory.Simple

/-! # Abelianness from the underlying coimage-image comparison -/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center

open Limits
open MonoidalCategory

/-- The general criterion applied below to the forgetful functor Z(C) ⥤ C. -/
alias abelianOfConservativeFunctor := CatLib.abelianOfConservativeFunctor

section ExactTensor

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

/-- A tensor product exact in each variable suffices for the center to be abelian.
The forgetful functor creates the finite limits and colimits used in the proof. -/
@[instance_reducible] def abelianOfExactTensor : Abelian (Center C) := by
  letI createsLimits (J : Type) [SmallCategory J] [FinCategory J] :
      CreatesLimitsOfShape J (forget C) :=
    ⟨fun {D} => TensorLimits.creates D⟩
  letI createsColimits (J : Type) [SmallCategory J] [FinCategory J] :
      CreatesColimitsOfShape J (forget C) := TensorColimits.createsShape
  letI : HasFiniteLimits (Center C) :=
    ⟨fun _ _ _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget C)⟩
  letI : HasFiniteColimits (Center C) :=
    ⟨fun _ _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget C)⟩
  letI : PreservesFiniteLimits (forget C) := ⟨fun _ _ _ => inferInstance⟩
  letI : PreservesFiniteColimits (forget C) := ⟨fun _ _ _ => inferInstance⟩
  exact CatLib.abelianOfConservativeFunctor (forget C)

end ExactTensor

/-- The Drinfeld center of a rigid abelian monoidal category is abelian, using the
pointwise addition on its hom groups. -/
instance {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [MonoidalPreadditive C] : Abelian (Center C) :=
  CatLib.abelianOfConservativeFunctor (forget C)

/-- Simplicity of the unit passes from a rigid abelian base to its Drinfeld center. -/
instance {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [MonoidalPreadditive C] [Simple (𝟙_ C)] : Simple (𝟙_ (Center C)) := by
  let : Simple ((forget C).obj (𝟙_ (Center C))) := inferInstanceAs (Simple (𝟙_ C))
  exact (forget C).simple_of_simple_obj _

/-- If every endomorphism of the underlying object is a unique scalar, the same
holds for its central endomorphisms. This applies in particular to the tensor unit. -/
theorem scalarEnd {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C]
    (X : Center C) (h : Function.Bijective (algebraMap k (End X.1))) :
    Function.Bijective (algebraMap k (End X)) := by
  have scalar (r : k) : ((algebraMap k (End X) r).asHom).f =
      (algebraMap k (End X.1) r).asHom := rfl
  constructor
  · intro r s hrs
    apply h.injective
    exact End.ext (by simpa only [scalar] using congrArg (fun z : End X => z.asHom.f) hrs)
  · intro f
    obtain ⟨r, hr⟩ := h.surjective (End.of f.asHom.f)
    exact ⟨r, End.ext (Center.ext _ _ ((scalar r).trans (congrArg End.asHom hr)))⟩

end CategoryTheory.Center
