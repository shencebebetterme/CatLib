/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:14:12 +08:00
-/
module

public import CatLib.CategoryTheory.ProjectiveSeparator
public import CatLib.TensorCategory.Module.FreeBimoduleEnd
public import CatLib.TensorCategory.Module.GeneratorEvaluation
public import CatLib.TensorCategory.Module.ExactPairGenerator

/-! # Projective generators for right exact bimodule endofunctors

The functor evaluating at a projective separator is exact and faithful,
and the universal arrow from that separator gives a projective separator.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "B" => M.endCat
local notation "A" => DualModuleCategory C M.carrier k

theorem eval_faithful (m : M.carrier) (sep : IsSeparator m) : (M.eval m).Faithful where
  map_injective {X Y} {f g} h := by
    apply RelativeCenter.Hom.ext
    exact DualModuleCategory.ext_of_separator k m sep X.1 f.f g.f h

theorem eval_leftExact (m : M.carrier) [Projective m] (sep : IsSeparator m) :
    PreservesFiniteLimits (M.eval m) := by
  let := RightExactModuleFunctor.evaluation_leftExact_of_separator k (C := C) M.carrier m sep
  let V := (unmopEquiv (RightExactModuleFunctor C M.carrier M.carrier k)).functor
  let : PreservesFiniteLimits (actionRight (A) m) := inferInstanceAs
    (PreservesFiniteLimits (V ⋙ RightExactModuleFunctor.evaluation k C M.carrier m))
  unfold eval
  infer_instance

theorem IsFreeEnd.projective_separator {M : FiniteBimoduleCategory.{z,w} k C D}
    {m : M.carrier} [Projective m] {X : M.endCat} {f : m ⟶ (M.eval m).obj X}
    (h : IsFreeEnd X f) (hs : IsSeparator m) :
    Projective X ∧ IsSeparator X := by
  let := M.eval_faithful m hs
  exact projective_separator_of_universal (M.eval m) hs f h.bijective

/-- A free endomorphism on a projective separator generates all right
exact bimodule endofunctors. All translates of the universal map are
universal even after right exact postcomposition. -/
theorem exists_free_end_generator :
    ∃ (m : M.carrier) (X : M.endCat) (f : m ⟶ (M.eval m).obj X),
      Projective m ∧ IsSeparator m ∧ Projective X ∧ IsSeparator X ∧ IsFreeEnd X f := by
  obtain ⟨m, hp, hs⟩ := FiniteAbelianCategory.exists_projective_separator (C := M.carrier) k
  obtain ⟨X, f, h⟩ := M.exists_freeEnd m
  obtain ⟨p, s⟩ := h.projective_separator hs
  exact ⟨m, X, f, hp, hs, p, s, h⟩

end CatLib.FiniteBimoduleCategory
