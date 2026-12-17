/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:16:36 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.BalancedOplax
public import CatLib.TensorCategory.Reconstruction.Weak.CounitalMaps
public import CatLib.TensorCategory.Reconstruction.Weak.Transport

/-! # Identification of the target algebra in EGNO 7.23.11

The component at the tensor unit, evaluated at 1, recovers the element
of R acting by left multiplication. This gives the algebra identification
and checks that the action on the tensor unit is precisely a ⋅ r = εₜ(ar).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

open Limits FiberEnd.Weak

namespace BimoduleTensor

variable (B : BimoduleTensor R F)
local notation "I" => 𝟙_ C

/-- The defining bimodule action is recovered by multiplication with the unit fiber. -/
theorem left_action (r : R) (X : C) (x : F.obj X) :
    (F.map (λ_ X).hom).hom (fiberMul F (B.unit r) x) = ((B.left r).asHom.app X).hom x := by
  have h := B.balance r (B.unit 1) x
  rw [B.right_unit, one_mul] at h
  rw [h, ← B.unit_left]
  exact congrArg (fun m => ModuleCat.Hom.hom m (((B.left r).asHom.app X).hom x))
    (show F.map (λ_ X).inv ≫ F.map (λ_ X).hom = 𝟙 _ by simp)

/-- Faithfulness of the base action follows just from the regular action on the unit. -/
theorem left_injective : Function.Injective B.left := by
  intro a b h
  have e := congrArg (fun f : End F => (f.asHom.app I).hom (B.unit 1)) h
  rw [B.left_unit, B.left_unit, mul_one, mul_one] at e
  exact B.unit.injective e

/-- The subalgebra of natural left multiplications by elements of R. -/
def base : Subalgebra k (End F) := B.left.range

/-- The explicit isomorphism from R to the base. -/
def baseEquiv : R ≃ₐ[k] B.base := AlgEquiv.ofInjective B.left B.left_injective

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

variable [F.OplaxMonoidal]
attribute [local instance] coalgebra

/-- The target of a is left multiplication by a(1). -/
theorem target_eq (a : End F) :
    WeakBialgebra.target k (End F) a =
      B.left (B.unit.symm ((a.asHom.app I).hom (B.unit 1))) := by
  refine End.ext (NatTrans.ext (funext fun X => ?_))
  rw [target_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [← B.left_action, LinearEquiv.apply_symm_apply, B.one]
  rfl

/-- The base subalgebra really is the image of the target counital map (7.93). -/
theorem target_range :
    LinearMap.range (WeakBialgebra.target k (End F)) = B.base.toSubmodule := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, (B.target_eq b).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨B.left r, by rw [B.target_eq, B.left_unit, mul_one, LinearEquiv.symm_apply_apply]; rfl⟩

/-- Transport along the unit comparison gives the weak representation action (p. 187). -/
theorem target_mul (a : End F) (r : R) :
    WeakBialgebra.target k (End F) (a * B.left r) =
      B.left (B.unit.symm ((a.asHom.app I).hom (B.unit r))) := by
  rw [B.target_eq]
  change B.left (B.unit.symm ((a.asHom.app I).hom (((B.left r).asHom.app I).hom (B.unit 1)))) = _
  rw [B.left_unit, mul_one]

variable [PreservesFiniteColimits F] [F.Faithful]
attribute [local instance] monoidalCategory

/-- Realize the underlying vector space of the tensor unit as the counital subalgebra. -/
def unitBaseEquiv : (𝟙_ (FiniteModuleRep k (End F))).V ≃ₗ[k] B.base :=
  B.unit.symm.trans B.baseEquiv.toLinearEquiv

/-- The unit is the usual target representation of a weak Hopf algebra. -/
theorem unit_action (a : End F) (v : (𝟙_ (FiniteModuleRep k (End F))).V) :
    (B.unitBaseEquiv ((𝟙_ (FiniteModuleRep k (End F))).ρ a v)).val =
      WeakBialgebra.target k (End F) (a * (B.unitBaseEquiv v).val) := by
  change B.left (B.unit.symm ((a.asHom.app I).hom v)) =
    WeakBialgebra.target k (End F) (a * B.left (B.unit.symm v))
  rw [B.target_mul, LinearEquiv.apply_symm_apply]

end BimoduleTensor
end CatLib
