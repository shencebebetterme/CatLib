/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:12:27 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenOperator
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Reducing norm estimates to unitary elements

Subtract an arbitrarily small real scalar to make a matrix invertible.
A singular expansion of an invertible element has full initial and final
projections, so that after rescaling it is the average of two unitaries.
The argument works in the original finite algebra, without picking blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local irreducible] IsPositiveTrace.schatten
variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

theorem exists_unit_shift (x : A) {ε : ℝ} (p : 0 < ε) :
    ∃ r : ℝ, r ∈ Set.Ioo 0 ε ∧ IsUnit (x - (r : ℂ) • (1 : A)) := by
  let L : Module.End ℂ A := LinearMap.mulLeft ℂ x
  obtain ⟨r,hr,n⟩ := (Set.Ioo_infinite p).exists_notMem_finite
    (L.finite_spectrum.preimage Complex.ofReal_injective.injOn)
  have a := (Module.End.isUnit_iff _).mp (IsUnit.sub_iff.mp ((spectrum.notMem_iff (r := (r:ℂ))).mp n))
  let u := x - (r : ℂ) • (1 : A)
  have e (y : A) : (L - algebraMap ℂ (Module.End ℂ A) (r : ℂ)) y = u*y := by
    change x*y - (r : ℂ) • y = (x - (r : ℂ) • (1 : A))*y
    rw [sub_mul,smul_mul_assoc,one_mul]
  obtain ⟨v,hv⟩ := a.surjective 1
  rw [e] at hv
  have h : v*u = 1 := a.injective (by rw [e,e,← mul_assoc,hv,one_mul,mul_one])
  exact ⟨r,hr,⟨⟨u,v,hv,h⟩,rfl⟩⟩

theorem exists_phase_pair {r c : ℝ} (p : 0 < c) (l : 0 ≤ r) (h : r ≤ c) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ((c/2 : ℝ) : ℂ) * (z + star z) = (r : ℂ) := by
  let t := r/c
  have u : t ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg l p.le) ((div_le_one p).mpr h)
  let z : ℂ := ⟨t,Real.sqrt (1 - t^2)⟩
  refine ⟨z,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_mk,← sq (Real.sqrt _),
      Real.sq_sqrt (sub_nonneg.mpr u),← sq,add_sub_cancel,one_pow]
  rw [Complex.star_def,Complex.add_conj,← Complex.ofReal_mul]
  change ((c/2 * (2*(r/c)) : ℝ) : ℂ) = _
  rw [show c/2 * (2*(r/c)) = r by field_simp]

namespace IsPositiveTrace
variable [StarRing A] [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

theorem range_unit {x : A} (h : IsUnit x) : ht.rangeProj x = 1 :=
  h.mul_right_cancel ((ht.range_mul x).trans (one_mul x).symm)

theorem expansion_unitary {x : A} (h : IsUnit x) {f : (ht.expansion x).Index → ℂ}
    (k : ∀ i, ‖f i‖ = 1) :
    let z := (ht.expansion x).frame.combine f
    star z*z = 1 ∧ z*star z = 1 := by
  let F := (ht.expansion x).frame
  refine ⟨(F.unitary_coefficients k).trans ((ht.range_star x).symm.trans (ht.range_unit h.star)),?_⟩
  have a := F.adjoint.unitary_coefficients (f := star f)
    (fun i => by rw [Pi.star_apply,norm_star,k])
  rw [← F.star_combine,star_star,F.adjoint_initial] at a
  exact a.trans (ht.range_unit h)

theorem unitary_sum {x : A} (h : IsUnit x) (p : 0 < ht.schatten 0 x) :
    ∃ u v : A, (star u*u = 1 ∧ u*star u = 1) ∧ (star v*v = 1 ∧ v*star v = 1) ∧
      x = ((ht.schatten 0 x/2 : ℝ) : ℂ) • (u+v) := by
  let D := ht.expansion x
  choose f k e using fun i => exists_phase_pair p (D.pos i).le (ht.singular_le x i)
  refine ⟨_,_,ht.expansion_unitary h k,ht.expansion_unitary h
    (f := star f) (fun i => by rw [Pi.star_apply,norm_star,k]),?_⟩
  rw [← map_add,← map_smul]
  exact D.combine.symm.trans (congrArg D.frame.combine (funext fun i => (e i).symm))

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [FiniteDimensional ℂ B]
    {u : B →ₗ[ℂ] ℂ} (hu : IsPositiveTrace u) (T : A →ₗ[ℂ] B)
    (h : ∀ x, star x*x = 1 → x*star x = 1 → hu.schatten 0 (T x) ≤ 1)
include h

theorem op_of_unit {x : A} (hx : IsUnit x) :
    hu.schatten 0 (T x) ≤ ht.schatten 0 x := by
  by_cases n : x = 0
  · rw [n,map_zero,ht.schatten_zero (by simp),hu.schatten_zero (by simp)]
  have p := ht.schatten_pos 0 n
  obtain ⟨a,b,ha,hb,e⟩ := ht.unitary_sum hx p
  conv_lhs => rw [e,map_smul,map_add,hu.schatten_smul (by simp),
    Complex.norm_of_nonneg (half_pos p).le]
  have k := (hu.schatten_add (by simp) (T a) (T b)).trans
    (add_le_add (h a ha.1 ha.2) (h b hb.1 hb.2))
  exact (mul_le_mul_of_nonneg_left k (half_pos p).le).trans_eq (by ring)

theorem op_of_unitary (x : A) : hu.schatten 0 (T x) ≤ ht.schatten 0 x := by
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨r,hr,k⟩ := exists_unit_shift x (half_pos p)
  have l := ht.op_of_unit hu T h k
  have m := ht.schatten_add (a := 0) (by simp) x (-((r : ℂ) • (1 : A)))
  rw [← sub_eq_add_neg,← neg_smul,ht.schatten_smul (by simp),norm_neg,
    Complex.norm_of_nonneg hr.1.le] at m
  have a := hu.schatten_add (a := 0) (by simp) (T (x - (r : ℂ) • (1 : A))) (T ((r : ℂ) • 1))
  rw [← map_add,sub_add_cancel,map_smul,hu.schatten_smul (by simp),
    Complex.norm_of_nonneg hr.1.le] at a
  linarith [mul_le_of_le_one_right hr.1.le (ht.op_projection_le (IsStarProjection.one A)),
    mul_le_of_le_one_right hr.1.le (h 1 (by simp) (by simp)),hr.2]

end IsPositiveTrace
end CatLib
