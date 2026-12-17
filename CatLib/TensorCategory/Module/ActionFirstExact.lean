/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:20:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactActionProjectives
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exactness in the acting variable (EGNO 7.3.3)

The evaluation functors out of the category of left exact endofunctors are
left exact. To recover preservation of epimorphisms one must also use
duality of the acting objects.
-/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    (M : Type*) [Category* M] [MonoidalLeftAction C M]

/-- Transpose a map out of an action object. Precomposition by `f` on the
acting object corresponds to postcomposition by its left adjoint mate. -/
theorem actionDualAdjunction_left_naturality {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) {m n : M} (g : Y ⊙ₗ m ⟶ n) :
    (actionDualAdjunction M (ᘁX : C) X).homEquiv m n (f ⊵ₗ m ≫ g) =
      (actionDualAdjunction M (ᘁY : C) Y).homEquiv m n g ≫ (leftAdjointMate f) ⊵ₗ n := by
  change ((λₗ[C] m).inv ≫ η_ (ᘁX : C) X ⊵ₗ m ≫ (αₗ (ᘁX : C) X m).hom) ≫ (ᘁX : C) ⊴ₗ (f ⊵ₗ m ≫ g) =
    (((λₗ[C] m).inv ≫ η_ (ᘁY : C) Y ⊵ₗ m ≫ (αₗ (ᘁY : C) Y m).hom) ≫ (ᘁY : C) ⊴ₗ g) ≫ (leftAdjointMate f) ⊵ₗ n
  have h := congrArg (fun h => h ⊵ₗ m) (coevaluation_comp_leftAdjointMate f).symm
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft] at h
  simp only [Category.assoc, actionHomRight_comp, action_exchange]
  have h' := h =≫ (αₗ (ᘁX : C) Y m).hom
  simpa [-actionHomLeft_action, Category.assoc] using (λₗ[C] m).inv ≫= h' =≫ (ᘁX : C) ⊴ₗ g

variable {M} (k : Type*) [Field k] [Abelian C] [MonoidalPreadditive C] [Linear k C]
    [MultiringCategory k C] [LeftRigidCategory C] [Abelian M]
    [∀ n : M, PreservesFiniteLimits (actionRight C n)]
include k

omit [Abelian M] in
/-- Left exactness in the acting variable for every module object implies
preservation of epimorphisms in the same variable. -/
theorem actionRight_preservesEpimorphisms (m : M) : (actionRight C m).PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  let S := ShortComplex.kernelSequence f
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) hf
  have : Mono (leftAdjointMate f) := (leftDual_shortExact k S hs).mono_f
  constructor
  intro n g h eq
  have : Mono ((leftAdjointMate f) ⊵ₗ n) := (actionRight C n).map_mono (leftAdjointMate f)
  apply ((actionDualAdjunction M (ᘁY : C) Y).homEquiv m n).injective
  apply (cancel_mono ((leftAdjointMate f) ⊵ₗ n)).mp
  rw [← actionDualAdjunction_left_naturality, ← actionDualAdjunction_left_naturality]
  exact congrArg ((actionDualAdjunction M (ᘁX : C) X).homEquiv m n) eq

/-- Thus the first-variable exactness required by Definition 7.3.1 follows
from its left exact half. -/
theorem actionRight_preservesFiniteColimits (m : M) : PreservesFiniteColimits (actionRight C m) := by
  have := actionRight_preservesEpimorphisms (C := C) k m
  have : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (actionRight C m)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end CatLib
