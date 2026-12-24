/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:02:29 +08:00
-/
module

public import CatLib.LinearAlgebra.ProjectionOverlap
public import CatLib.LinearAlgebra.SchattenHolder
public import CatLib.LinearAlgebra.TracePositiveNorm

/-! # Modulus and polar factor for a finite trace

Retain the zero singular space, even if its projection is zero.
This gives a resolution of the identity for all inputs, including zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Ring A] [StarRing A]

namespace PartialFrame
variable [Fintype I] (F : PartialFrame I A)

def resolution : ProjectionFamily (Option I) A where
  proj i := i.elim (1 - F.initial) F.source
  projection := by
    rintro (_|i)
    · exact F.initial_projection.one_sub
    exact F.source_projection _
  orthogonal := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · change (1-F.initial) * F.source j = 0
      rw [sub_mul,one_mul,F.initial_mul,sub_self]
    · change F.source i * (1-F.initial) = 0
      rw [mul_sub,mul_one,source,mul_assoc _ _ F.initial,F.vec_initial,sub_self]
    exact F.source_other fun e => h (congrArg some e)
  complete := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _

theorem resolution_diag [Algebra ℂ A] (f : I → ℝ) :
    F.resolution.diag (fun i => i.elim 0 f) = ∑ i, (f i : ℂ) • F.source i := by
  rw [ProjectionFamily.diag,Fintype.sum_option]
  simp [resolution]

end PartialFrame

variable [Algebra ℂ A] [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ}
    (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
namespace IsPositiveTrace
local notation "s" => ht.schatten

def polar (x : A) : A := (ht.expansion x).frame.combine 1

def singularValue (x : A) (i : Option (ht.expansion x).Index) : ℝ :=
  i.elim 0 (ht.expansion x).value

/-- Functional calculus of the right modulus, including the kernel. -/
def absApply (x : A) (f : ℝ → ℝ) : A :=
  (ht.expansion x).frame.resolution.diag (fun i => f (ht.singularValue x i))

def modulus (x : A) : A := ht.absApply x id

theorem singularValue_mem (x : A) (i : Option (ht.expansion x).Index) :
    ht.singularValue x i ∈ Set.Icc (0 : ℝ) (s 0 x) := by
  cases i with
  | none => exact ⟨le_rfl,ht.schatten_nonneg _ _⟩
  | some i => exact ⟨((ht.expansion x).pos i).le,ht.singular_le _ i⟩

theorem modulus_positive (x : A) : IsStarSquare (ht.modulus x) :=
  (ht.expansion x).frame.resolution.diag_positive (fun i => (ht.singularValue_mem x i).1)

theorem modulus_sum (x : A) :
    ht.modulus x = ∑ i, ((ht.expansion x).value i : ℂ) • (ht.expansion x).frame.source i :=
  (ht.expansion x).frame.resolution_diag _

theorem modulus_trace (x : A) : (t (ht.modulus x)).re = s 1 x := by
  rw [ht.schatten_one,modulus,absApply,ProjectionFamily.trace_diag,Fintype.sum_option]
  simp only [id_eq,singularValue,Option.elim_none,Option.elim_some,mul_zero,zero_add]
  rfl

theorem polar_adjoint (x : A) : star (ht.polar x) * x = ht.modulus x := by
  let D := ht.expansion x
  rw [ht.modulus_sum]
  conv_lhs => rhs; rw [← D.combine]
  rw [polar,PartialFrame.combine_mul]
  simp only [Pi.one_apply,star_one,one_mul,SingularExpansion.coeff,D]

theorem polar_mul (x : A) : ht.polar x * ht.modulus x = x := by
  let D := ht.expansion x
  rw [ht.modulus_sum,mul_sum]
  refine Eq.trans ?_ D.expand
  rw [PartialFrame.combine_eq]
  exact sum_congr rfl fun i _ => by
    rw [mul_smul_comm,polar,PartialFrame.combine_source,Pi.one_apply,one_smul]

theorem modulus_sq (x : A) : ht.modulus x * ht.modulus x = star x * x := by
  calc
    _ = star (star (ht.polar x) * x) * ht.modulus x := by
      rw [ht.polar_adjoint,(ht.modulus_positive _).star_eq]
    _ = _ := by rw [star_mul,star_star,mul_assoc,ht.polar_mul]

theorem polar_projection (x : A) :
    star (ht.polar x) * ht.polar x = ht.rangeProj (star x) := by
  rw [polar,PartialFrame.combine_mul,ht.range_star]
  simp [PartialFrame.initial]

theorem polar_partial (x : A) : ht.polar x * star (ht.polar x) * ht.polar x = ht.polar x := by
  rw [mul_assoc,ht.polar_projection,ht.range_star,polar,PartialFrame.combine_initial]

theorem polar_bound (x : A) : s 0 (ht.polar x) ≤ 1 := by
  rw [polar,ht.schatten_combine (by simp),lp_zero,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp

theorem left_contraction {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {u : A} (hu : s 0 u ≤ 1) (x : A) : s a (u*x) ≤ s a x :=
  (ht.product_holder le_rfl ha.1 ha.2 (zero_add _) u x).trans
    (mul_le_of_le_one_left (ht.schatten_nonneg _ _) hu)

theorem right_contraction {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {u : A} (hu : s 0 u ≤ 1) (x : A) : s a (x*u) ≤ s a x :=
  (ht.product_holder ha.1 le_rfl ha.2 (add_zero _) x u).trans
    (mul_le_of_le_one_right (ht.schatten_nonneg _ _) hu)

theorem schatten_modulus {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    s a (ht.modulus x) = s a x := by
  apply le_antisymm
  · rw [← ht.polar_adjoint]
    exact ht.left_contraction ha (by rw [ht.schatten_star (by simp)]; exact ht.polar_bound _) _
  exact (congrArg (s a) (ht.polar_mul x).symm).trans_le
    (ht.left_contraction ha (ht.polar_bound x) _)

end IsPositiveTrace
end CatLib
