/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:29:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.VectorRestriction
public import CatLib.CategoryTheory.Abelian.Finite

/-! # Finite probes detect maps out of pure tensors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Classical
set_option maxHeartbeats 650000
universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
variable (T : RightExactBalancedFunctor A M N P k)

namespace vectorRestriction

open DeligneTensorProduct

theorem probe_finite [LocallyFinite k P] (X : P) :
    finiteValues k P (dualHomProbe X) := by
  intro Y
  let U := ModuleCat.of k (Y ⟶ X)
  let V := ModuleCat.of k (X ⟶ X)
  let : FiniteDimensional k (U →ₗ[k] V) := inferInstanceAs
    (FiniteDimensional k ((Y ⟶ X) →ₗ[k] (X ⟶ X)))
  exact (show FiniteDimensional k (U ⟶ V) from Module.Finite.of_surjective
    (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap (ModuleCat.homLinearEquiv (S := k)).symm.surjective)

theorem detects_zero [LocallyFinite k P] [e : (vectorRestriction T).Faithful]
    {X Y : P} (f : X ⟶ Y)
    (h : ∀ m n, ∀ g : T.obj.toFunctor.obj (m,n) ⟶ X, g ≫ f = 0) : f = 0 := by
  apply zero_of_dual_probes T _ f h
  intro Z
  exact fun _ _ => detect T ⟨_,probe_finite Z⟩ ⟨_,probe_finite Z⟩

end vectorRestriction
end CatLib
