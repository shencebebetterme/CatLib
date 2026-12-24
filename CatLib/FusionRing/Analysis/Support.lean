/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:05:42 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Young

/-! # Support of fusion convolution

Proposition 5.16 of Liu, Palcoux and Wu for all atom weights.
The support of a product is contained in the union of the supports of
the basis products, with equality for nonnegative inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*}

def indicator (s : Set I) (i : I) : ℂ := if i ∈ s then 1 else 0

def supportProj (x : I → ℂ) := indicator (Function.support x)

theorem indicator_eq_one {s : Set I} {i : I} : indicator s i = 1 ↔ i ∈ s := by
  simp [indicator]

theorem indicator_ne_zero {s : Set I} {i : I} : indicator s i ≠ 0 ↔ i ∈ s := by
  simp [indicator]

theorem indicator_nonneg (s : Set I) : 0 ≤ indicator s := by
  intro i
  simp only [indicator,Pi.zero_apply]
  split <;> simp

theorem indicator_projection (s : Set I) : IsStarProjection (indicator s) := by
  constructor
  · change indicator s * indicator s = _
    ext1 i
    simp [indicator]
  · change star (indicator s) = _
    ext1 i
    simp [indicator,apply_ite star]

theorem projection_coord {p : I → ℂ} (hp : IsStarProjection p) (i : I) : p i = 0 ∨ p i = 1 :=
  eq_zero_or_one_of_sq_eq_self (by
    rw [sq]
    exact congrFun (show p * p = p from hp.isIdempotentElem) i)

theorem supportProj_eq {p : I → ℂ} (hp : IsStarProjection p) : supportProj p = p := by
  ext1 i
  rcases projection_coord hp i with e|e <;> simp [supportProj,indicator,e]

theorem projection_nonneg {p : I → ℂ} (hp : IsStarProjection p) : 0 ≤ p :=
  (supportProj_eq hp) ▸ indicator_nonneg (Function.support p)

theorem indicator_le {s t : Set I} : indicator s ≤ indicator t ↔ s ⊆ t := by
  constructor
  · intro h i hi
    by_contra n
    exact (not_le_of_gt (zero_lt_one : (0 : ℂ) < 1)) (by simpa [indicator,hi,n] using h i)
  · intro h i
    by_cases hi : i ∈ s
    · rw [indicator_eq_one.mpr hi,indicator_eq_one.mpr (h hi)]
    · simpa only [indicator,ite_eq_right hi,Pi.zero_apply] using (indicator_nonneg t i)

theorem supportProj_ne {x : I → ℂ} {i : I} : supportProj x i ≠ 0 ↔ x i ≠ 0 :=
  indicator_ne_zero

theorem supportProj_nonzero {x : I → ℂ} (h : x ≠ 0) : supportProj x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact fun e => supportProj_ne.mpr hi (congrFun e i)

variable [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem convolution_ne {x y : I → ℂ} {k : I} (h : P.convolution x y k ≠ 0) :
    ∃ i j, x i ≠ 0 ∧ y j ≠ 0 ∧ 0 < P.kernel i j k := by
  by_contra! n
  apply (mul_ne_zero (P.measure_ne k) h)
  rw [P.convolution_kernel]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : x i = 0
  · rw [hi,zero_mul,mul_zero]
  by_cases hj : y j = 0
  · rw [hj,mul_zero,mul_zero]
  rw [le_antisymm (n i j hi hj) (P.kernel_nonneg _ _ _),Complex.ofReal_zero,zero_mul]

theorem convolution_ne_iff {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : I) :
    P.convolution x y k ≠ 0 ↔ ∃ i j, x i ≠ 0 ∧ y j ≠ 0 ∧ 0 < P.kernel i j k := by
  refine ⟨fun h => P.convolution_ne h,?_⟩
  rintro ⟨i,j,hi,hj,hk⟩
  have nn (a b : I) : 0 ≤ P.kernel a b k * (‖x a‖ * ‖y b‖) :=
    mul_nonneg (P.kernel_nonneg _ _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have t : 0 < P.measure k * ‖P.convolution x y k‖ := by
    rw [P.convolution_bound_eq hx hy]
    exact sum_pos' (fun a _ => sum_nonneg fun b _ => nn a b)
      ⟨i,mem_univ _,sum_pos' (fun b _ => nn i b)
        ⟨j,mem_univ _,mul_pos hk (mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj))⟩⟩
  exact fun h => t.ne' (by rw [h,norm_zero,mul_zero])

theorem convolution_support_le {x y u v : I → ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Function.support x ⊆ Function.support u)
    (hy : Function.support y ⊆ Function.support v) :
    Function.support (P.convolution x y) ⊆ Function.support (P.convolution u v) := by
  intro k h
  obtain ⟨i,j,hi,hj,hk⟩ := P.convolution_ne h
  exact (P.convolution_ne_iff hu hv k).mpr ⟨i,j,hx hi,hy hj,hk⟩

theorem support_convolution_le (x y : I → ℂ) :
    supportProj (P.convolution x y) ≤ supportProj (P.convolution (supportProj x) (supportProj y)) :=
  indicator_le.mpr (P.convolution_support_le (indicator_nonneg _) (indicator_nonneg _)
    (fun _ h => supportProj_ne.mpr h) (fun _ h => supportProj_ne.mpr h))

theorem support_convolution {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    supportProj (P.convolution x y) = supportProj (P.convolution (supportProj x) (supportProj y)) :=
  le_antisymm (P.support_convolution_le _ _) (indicator_le.mpr (P.convolution_support_le hx hy
    (fun _ h => supportProj_ne.mp h) (fun _ h => supportProj_ne.mp h)))

def size (x : I → ℂ) := P.lpNorm 1 (supportProj x)

theorem size_pos {x : I → ℂ} (h : x ≠ 0) : 0 < P.size x :=
  WeightedLp.lp_pos P.measure_pos 1 (supportProj_nonzero h)

theorem size_projection {p : I → ℂ} (hp : IsStarProjection p) : P.size p = P.lpNorm 1 p := by
  rw [size,supportProj_eq hp]

theorem projection_le_one {p : I → ℂ} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rcases projection_coord hp i with e|e <;> simp [e]

theorem size_integral (x : I → ℂ) : (P.size x : ℂ) = P.integral (supportProj x) := by
  rw [size,P.lpNorm_one,Complex.ofReal_sum,P.integral_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases projection_coord (indicator_projection (Function.support x)) i with h|h <;>
    simp [supportProj,measure,h]

end CatLib.FusionBialgebra
