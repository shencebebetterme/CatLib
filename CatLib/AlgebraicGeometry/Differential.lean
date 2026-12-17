/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:36:19 +08:00
-/
module

public import CatLib.AlgebraicGeometry.TangentLifts
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Differentials at rational points

For `x : A →ₐ[k] k`, the universal first-order variation sends `a` to the class of
`a - x(a)` in `m / m²`. Surjectivity of the tangent map at a rational point is
equivalent to injectivity of the induced map on cotangent spaces.
-/

@[expose] public section
noncomputable section

namespace CatLib.Affine

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The linear projection onto `m = ker x` along the constants. -/
def centered (x : A →ₐ[k] k) : A →ₗ[k] RingHom.ker x where
  toFun a := ⟨a - algebraMap k A (x a), by simp [RingHom.mem_ker]⟩
  map_add' a b := by
    apply Subtype.ext
    simp [add_sub_add_comm]
  map_smul' r a := by
    apply Subtype.ext
    simp [Algebra.smul_def, mul_sub]

/-- The universal differential at `x`, given by `dₓ a = [a - x(a)]`. -/
def differentialAt (x : A →ₐ[k] k) : A →ₗ[k] (RingHom.ker x).Cotangent :=
  ((RingHom.ker x).toCotangent.restrictScalars k).comp (centered x)

@[simp] theorem differentialAt_one (x : A →ₐ[k] k) : differentialAt x 1 = 0 := by
  have h : centered x 1 = 0 := Subtype.ext (by simp [centered])
  simp [differentialAt, h]

theorem differentialAt_mul (x : A →ₐ[k] k) (a b : A) :
    differentialAt x (a * b) = x a • differentialAt x b + x b • differentialAt x a := by
  have h : centered x (a * b) = a • centered x b + algebraMap k A (x b) • centered x a := by
    apply Subtype.ext
    simp [centered, Algebra.smul_def]
    ring
  simp only [differentialAt, LinearMap.comp_apply, LinearMap.restrictScalars_apply, h,
    map_add, map_smul, cotangent_smul x, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- The pullback `mₓ / mₓ² → mₑ / mₑ²` for `x = e ∘ f`. -/
def cotangentMap (f : A →ₐ[k] B) (e : B →ₐ[k] k) :
    (RingHom.ker (e.comp f)).Cotangent →ₗ[k] (RingHom.ker e).Cotangent :=
  Ideal.mapCotangent _ _ f le_rfl

theorem cotangentMap_differentialAt (f : A →ₐ[k] B) (e : B →ₐ[k] k) (a : A) :
    cotangentMap f e (differentialAt (e.comp f) a) = differentialAt e (f a) := by
  change (RingHom.ker e).toCotangent
    ⟨f (centered (e.comp f) a), (centered (e.comp f) a).property⟩ =
    (RingHom.ker e).toCotangent (centered e (f a))
  apply congrArg (RingHom.ker e).toCotangent
  apply Subtype.ext
  simp [centered]

/-- Surjectivity of the differential of `Spec B → Spec A` at `e`. -/
def TangentSurjective (f : A →ₐ[k] B) (e : B →ₐ[k] k) : Prop :=
  Function.Surjective (cotangentMap f e).dualMap

theorem tangentSurjective_iff (f : A →ₐ[k] B) (e : B →ₐ[k] k) :
    TangentSurjective f e ↔ Function.Injective (cotangentMap f e) :=
  LinearMap.dualMap_surjective_iff

/-- A right inverse to the differential suffices, in arbitrary dimension. -/
theorem TangentSurjective.retraction {f : A →ₐ[k] B} {e : B →ₐ[k] k}
    (h : TangentSurjective f e) :
    ∃ r : (RingHom.ker e).Cotangent →ₗ[k] (RingHom.ker (e.comp f)).Cotangent,
      ∀ a, r (differentialAt e (f a)) = differentialAt (e.comp f) a := by
  obtain ⟨r, hr⟩ := (cotangentMap f e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((tangentSurjective_iff f e).mp h))
  exact ⟨r, fun a => by rw [← cotangentMap_differentialAt]; exact DFunLike.congr_fun hr _⟩

end CatLib.Affine
