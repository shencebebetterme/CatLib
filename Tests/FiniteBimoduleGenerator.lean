/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:15:01 +08:00
-/
import CatLib.TensorCategory.Module.FiniteBimoduleGenerator

noncomputable section

open CatLib CategoryTheory Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual

universe v z
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,v} k C D)

example (m : M.carrier) [Projective m] (h : IsSeparator m) :
    PreservesFiniteLimits (M.eval m) := M.eval_leftExact m h

example : ∃ X : M.endCat, Projective X ∧ IsSeparator X := by
  obtain ⟨_, X, _, _, _, hp, hs, _⟩ := M.exists_free_end_generator
  exact ⟨X, hp, hs⟩

example (m : M.carrier) [Projective m] :
    ∃ (X : M.endCat) (f : m ⟶ (M.eval m).obj X),
      ∀ Y : M.endCat, Function.Bijective (fun g : X ⟶ Y => f ≫ (M.eval m).map g) := by
  obtain ⟨X,f,h⟩ := M.exists_freeEnd m
  exact ⟨X,f,h.bijective⟩

#print axioms CatLib.FiniteBimoduleCategory.exists_free_end_generator
