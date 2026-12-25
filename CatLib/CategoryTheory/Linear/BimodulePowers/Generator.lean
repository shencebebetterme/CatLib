/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:41:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.FreeEnd
public import Mathlib.CategoryTheory.Generator.Basic


/-! # A projective generator for all bimodules

The arrows on page 17 of Davydov are the counit and the unit for the
free functor on the left of the forgetful functor. Projectivity uses
surjectivity of the underlying maps of epimorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}

open CatLib.Frobenius.Hochschild
variable (k R)

abbrev forget : Modules k R ⥤ ground k := Bimod.forget (Mon.mk (object k R))

abbrev induce : ground k ⥤ Modules k R := freeBimodFunctor (object k R)

/-- The free bimodule functor is left adjoint to the underlying module. -/
def freeAdjunction : induce k R ⊣ forget k R := freeBimodAdjunction (object k R)

theorem freeAdjunction_unit (V : ModuleCat.{u} k) (v : V) :
    ((freeAdjunction k R).unit.app V).hom v = ((1 : R) ⊗ₜ[k] v) ⊗ₜ[k] (1 : R) := by
  change ((freeBimodAdjunction (object k R)).unit.app V).hom v = _
  rw [freeBimodAdjunction_unit]
  change ((algebraMap k R 1) ⊗ₜ[k] v) ⊗ₜ[k] (algebraMap k R 1) = _
  rw [map_one]

variable {k R}

theorem freeAdjunction_counit (M : Modules k R) (a : R) (m : M.X) (b : R) :
    underlying ((freeAdjunction k R).counit.app M) ((a ⊗ₜ[k] m) ⊗ₜ[k] b) =
      left M a (right M b m) := by
  change ((freeBimodAdjunction (object k R)).counit.app M).hom.hom _ = _
  rw [freeBimodAdjunction_counit, ← middle]
  rfl

theorem underlying_surjective {M N : Modules k R} (f : M ⟶ N) [Epi f] :
    Function.Surjective (underlying f) := by
  let := bimod_forget_preserves (Mon.mk (object k R)) (Mon.mk (object k R)) WalkingSpan
  exact (ModuleCat.epi_iff_surjective ((forget k R).map f)).mp inferInstance

variable (k R)

theorem free_projective : Projective (free k R) where
  factors {M N} f e _ := by
    obtain ⟨x,hx⟩ := underlying_surjective e (underlying f (generator k R))
    refine ⟨onGenerator M x, free_ext _ ?_⟩
    rw [underlying_comp, onGenerator_apply, hx]

theorem free_separator : IsSeparator (free k R) := by
  apply (isSeparator_def _).mpr
  intro M N f g h
  refine hom_ext fun x => ?_
  have e := congrArg (fun u => underlying u (generator k R)) (h (onGenerator M x))
  rwa [underlying_comp, underlying_comp, onGenerator_apply] at e

theorem projective_generator : Projective (free k R) ∧ IsSeparator (free k R) :=
  ⟨free_projective k R, free_separator k R⟩

end CatLib.BimodulePowers
