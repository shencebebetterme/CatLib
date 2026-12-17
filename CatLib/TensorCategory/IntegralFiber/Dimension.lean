/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:59:36 +08:00
-/
module

public import CatLib.TensorCategory.IntegralFiber.Functor
public import CatLib.TensorCategory.Module.RelativeDeligneDominance
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Exactness and faithfulness of the integral fiber functor (EGNO 6.1.14)

Projectivity makes the represented functor exact. The positive dimension
of a nonzero object, together with (6.4), shows that it detects zero objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleProjectiveCovers
open CategoryTheory Limits Opposite GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe w u
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] [Finite (SimpleClass C)]
    (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

local notation "W" => P.integralFiber k h

instance integralFiber_preservesFiniteLimits : PreservesFiniteLimits W := by
  have : PreservesFiniteLimits (W ⋙ forget _) :=
    inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op (P.integralRegularObject k h))))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget _)

instance integralFiber_preservesFiniteColimits : PreservesFiniteColimits W :=
  linearCoyoneda_preservesFiniteColimits_of_projective k (P.integralRegularObject k h)

instance integralFiber_faithful : (W).Faithful := by
  apply faithful_of_detects_zero
  intro X hz
  by_contra hn
  let := ModuleCat.subsingleton_of_isZero hz
  let := Fintype.ofFinite (SimpleClass C)
  have e := P.integralFiber_finrank k h X
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, P.fpDim_eq_dimensionCharacter k] at e
  exact (fpDim_of_pos k X hn).ne e

/-- The regular projective represents a faithful exact linear functor. -/
theorem integralFiberBase : IsFiberFunctorBase k W :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun _ => inferInstance⟩

/-- In particular, the integral regular object is a projective generator. -/
theorem integralRegularObject_isSeparator : IsSeparator (P.integralRegularObject k h) :=
  (isSeparator_iff_faithful_coyoneda_obj _).mpr
    (inferInstanceAs (W ⋙ forget _).Faithful)

end CatLib.SimpleProjectiveCovers
