/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:20:30 +08:00
-/
module

public import CatLib.LinearAlgebra.PartialFrame

/-! # Algebraic singular-value expansion for a faithful trace

Apply the spectral theorem to `x* x`. On each nonzero spectral
subspace, divide `x` by the positive square root of the eigenvalue.
The zero spectral subspace is killed by `x`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

namespace SpectralResolution
variable {x : A} (D : SpectralResolution (star x * x))

theorem gram (i j : D.Index) : star (x * D.proj i) * (x * D.proj j) =
    (D.value j : ℂ) • (D.proj i * D.proj j) := by
  rw [star_mul,show star (D.proj i) = _ from (D.projection _).isSelfAdjoint,mul_assoc,
    ← mul_assoc (star x),D.eigen,mul_smul_comm]

theorem gram_self (i : D.Index) :
    star (x * D.proj i) * (x * D.proj i) = (D.value i : ℂ) • D.proj i := by
  rw [D.gram,(D.projection _).isIdempotentElem.eq]

abbrev Active := {i // 0 < D.value i}

def sigma (i : D.Active) : ℝ := Real.sqrt (D.value i)

theorem sigma_pos (i : D.Active) : 0 < D.sigma i := Real.sqrt_pos.mpr i.property

theorem sigma_ne (i : D.Active) : (D.sigma i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (D.sigma_pos i).ne'

def direction (i : D.Active) : A := (D.sigma i : ℂ)⁻¹ • (x * D.proj i)

variable [StarModule ℂ A]

theorem direction_source (i : D.Active) : star (D.direction i) * D.direction i = D.proj i := by
  rw [direction,star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,D.gram_self,smul_smul,← sq,inv_pow,← Complex.ofReal_pow,sigma,
    Real.sq_sqrt i.property.le,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr i.property.ne')]

theorem direction_ne (i : D.Active) : D.direction i ≠ 0 := by
  intro e
  have k := D.direction_source i
  rw [e,mul_zero] at k
  exact D.nonzero i k.symm

def frame : PartialFrame D.Active A where
  vec := D.direction
  nonzero := D.direction_ne
  partial_iso i := by
    rw [mul_assoc,D.direction_source,direction,smul_mul_assoc,mul_assoc,
      (D.projection _).isIdempotentElem.eq]
  left := by
    intro i j h
    rw [direction,direction,star_smul,smul_mul_assoc,mul_smul_comm,D.gram,
      D.orthogonal (show i.val ≠ j.val from fun t => h (Subtype.ext t)),
      smul_zero,smul_zero,smul_zero]
  right := by
    intro i j h
    rw [direction,direction,star_smul,smul_mul_assoc,mul_smul_comm,star_mul,
      show star (D.proj j) = _ from (D.projection _).isSelfAdjoint,mul_assoc,
      ← mul_assoc (D.proj i),D.orthogonal (show i.val ≠ j.val from fun t => h (Subtype.ext t)),
      zero_mul,mul_zero,smul_zero,smul_zero]

variable {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
include ht in
theorem expand :
    D.frame.combine (fun i => (D.sigma i : ℂ)) = x := by
  have zero : ∑ i : {i // ¬0 < D.value i}, x * D.proj i = 0 := by
    refine sum_eq_zero fun i _ => ht.eq_zero_of_star_mul_self ?_
    have e := le_antisymm (le_of_not_gt i.property) (ht.value_nonneg D i)
    rw [D.gram_self,e,Complex.ofReal_zero,zero_smul]
  have e := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < D.value i) (fun i => x * D.proj i)
  rw [zero,add_zero] at e
  conv_rhs at e => rw [← mul_sum,D.complete,mul_one]
  rw [PartialFrame.combine_eq]
  refine Eq.trans ?_ e
  exact sum_congr rfl fun i _ => smul_inv_smul₀ (D.sigma_ne i) _

end SpectralResolution

namespace IsPositiveTrace
variable [StarModule ℂ A] [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

def expansion (x : A) : SingularExpansion x :=
  let D := ht.spectralResolution (show star (star x * x) = _ by rw [star_mul,star_star])
  ⟨D.Active,D.frame,D.sigma,D.sigma_pos,D.expand ht⟩

end IsPositiveTrace

end CatLib
