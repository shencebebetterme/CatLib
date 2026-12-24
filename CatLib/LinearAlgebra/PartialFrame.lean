/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:19:42 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceSpectrum

/-! # Orthogonal families of partial isometries

These families model the left and right singular subspaces of an
element of a tracial star algebra. Coefficients can vary independently.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Ring A] [StarRing A]

structure PartialFrame (I A : Type*) [Ring A] [StarRing A] where
  vec : I → A
  nonzero : ∀ i, vec i ≠ 0
  partial_iso : ∀ i, vec i * star (vec i) * vec i = vec i
  left : ∀ ⦃i j⦄, i ≠ j → star (vec i) * vec j = 0
  right : ∀ ⦃i j⦄, i ≠ j → vec i * star (vec j) = 0

namespace PartialFrame
variable (F : PartialFrame I A)
local notation "v" => F.vec

def adjoint : PartialFrame I A where
  vec i := star (v i)
  nonzero i := star_ne_zero.mpr (F.nonzero i)
  partial_iso i := by
    simpa only [star_mul,star_star,mul_assoc] using congrArg star (F.partial_iso i)
  left := fun _ _ h => by rw [star_star,F.right h]
  right := fun _ _ h => by rw [star_star,F.left h]

def source (i : I) : A := star (v i) * v i

def target (i : I) : A := v i * star (v i)

theorem adjoint_source (i : I) : F.adjoint.source i = F.target i := by
  simp [source,target,adjoint]

theorem adjoint_target (i : I) : F.adjoint.target i = F.source i := by
  simp [source,target,adjoint]

theorem vec_source (i : I) : v i * F.source i = v i := by
  rw [source,← mul_assoc,F.partial_iso]

theorem target_vec (i : I) : F.target i * v i = v i := F.partial_iso i

theorem source_nonzero (i : I) : F.source i ≠ 0 := fun h =>
  F.nonzero i (by rw [← F.vec_source i,h,mul_zero])

theorem target_nonzero (i : I) : F.target i ≠ 0 := by
  rw [← F.adjoint_source]
  exact F.adjoint.source_nonzero i

theorem source_projection (i : I) : IsStarProjection (F.source i) := by
  constructor
  · change (star (v i) * v i) * F.source i = _
    rw [mul_assoc,F.vec_source]
    rfl
  · change star (F.source i) = F.source i
    rw [source,star_mul,star_star]

theorem target_projection (i : I) : IsStarProjection (F.target i) := by
  rw [← F.adjoint_source]
  exact F.adjoint.source_projection i

theorem vec_source_other {i j : I} (h : i ≠ j) : v i * F.source j = 0 := by
  rw [source,← mul_assoc,F.right h,zero_mul]

theorem source_other {i j : I} (h : i ≠ j) : F.source i * F.source j = 0 := by
  change star (v i) * v i * F.source j = 0
  rw [mul_assoc,F.vec_source_other h,mul_zero]

theorem target_other {i j : I} (h : i ≠ j) : F.target i * F.target j = 0 := by
  rw [← F.adjoint_source,← F.adjoint_source,F.adjoint.source_other h]

variable [Fintype I]

def initial : A := ∑ i, F.source i

def finalProj : A := ∑ i, F.target i

theorem adjoint_initial : F.adjoint.initial = F.finalProj := by simp [initial,finalProj,adjoint_source]

theorem adjoint_final : F.adjoint.finalProj = F.initial := by simp [initial,finalProj,adjoint_target]

theorem initial_mul (i : I) : F.initial * F.source i = F.source i := by
  rw [initial,sum_mul,Fintype.sum_eq_single i (fun _ h => F.source_other h)]
  exact (F.source_projection _).isIdempotentElem

theorem vec_initial (i : I) : v i * F.initial = v i := by
  rw [initial,mul_sum,Fintype.sum_eq_single i (fun _ h => F.vec_source_other h.symm),F.vec_source]

theorem initial_projection : IsStarProjection F.initial := by
  constructor
  · change F.initial * ∑ i, F.source i = _
    simp only [mul_sum,F.initial_mul]
    rfl
  · change star F.initial = F.initial
    rw [initial,star_sum]
    exact sum_congr rfl fun i _ => (F.source_projection i).isSelfAdjoint

theorem final_projection : IsStarProjection F.finalProj := by
  rw [← F.adjoint_initial]
  exact F.adjoint.initial_projection

variable [Algebra ℂ A]

def combine : (I → ℂ) →ₗ[ℂ] A where
  toFun f := ∑ i, f i • v i
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem combine_eq (f : I → ℂ) : F.combine f = ∑ i, f i • v i := rfl

theorem combine_source (f : I → ℂ) (i : I) : F.combine f * F.source i = f i • v i := by
  rw [F.combine_eq,sum_mul,Fintype.sum_eq_single i,smul_mul_assoc,F.vec_source]
  exact fun j h => by rw [smul_mul_assoc,F.vec_source_other h,smul_zero]

theorem vec_combine (f : I → ℂ) (i : I) : star (v i) * F.combine f = f i • F.source i := by
  rw [F.combine_eq,mul_sum,Fintype.sum_eq_single i,mul_smul_comm,source]
  exact fun j h => by rw [mul_smul_comm,F.left h.symm,smul_zero]

theorem combine_initial (f : I → ℂ) : F.combine f * F.initial = F.combine f := by
  simp only [F.combine_eq,sum_mul,smul_mul_assoc,F.vec_initial]

variable [StarModule ℂ A]

theorem star_combine (f : I → ℂ) : star (F.combine f) = F.adjoint.combine (star f) := by
  simp only [combine_eq,star_sum,star_smul,Pi.star_apply,adjoint]

theorem combine_mul (f g : I → ℂ) :
    star (F.combine f) * F.combine g = ∑ i, (star (f i) * g i) • F.source i := by
  rw [F.combine_eq f,star_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [star_smul,smul_mul_assoc,F.vec_combine,smul_smul]

theorem combine_mul_source (f : I → ℂ) (i : I) :
    star (F.combine f) * F.combine f * F.source i = ((‖f i‖ ^ 2 : ℝ) : ℂ) • F.source i := by
  rw [F.combine_mul,sum_mul,Fintype.sum_eq_single i,smul_mul_assoc,
    (F.source_projection i).isIdempotentElem.eq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]
  exact fun j h => by rw [smul_mul_assoc,F.source_other h,smul_zero]

end PartialFrame

/-- A singular expansion omitting the zero singular space. -/
structure SingularExpansion [Algebra ℂ A] (x : A) where
  Index : Type
  [finite : Fintype Index]
  frame : PartialFrame Index A
  value : Index → ℝ
  pos : ∀ i, 0 < value i
  expand : frame.combine (fun i => (value i : ℂ)) = x

attribute [instance] SingularExpansion.finite

end CatLib
