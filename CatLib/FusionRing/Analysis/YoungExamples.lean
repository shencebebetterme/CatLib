/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:55:41 +08:00
-/
module

public import CatLib.FusionRing.Analysis.KleinWeights
public import CatLib.FusionRing.Analysis.YoungAlignment

/-! # Dual Young alone does not propagate an interior equality

In a commutative canonical fusion bialgebra with dual Young, two
point masses realize equality for reciprocal exponents `5/6,5/6,2/3`.
Their convolution violates the trace-norm inequality. Thus (1)
does not imply (2) in Liu–Palcoux–Wu, Theorem 6.19, under the
general weight convention of Definition 2.13.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open FiniteGroup
open scoped Classical CatLib.FusionBialgebra.FiniteGroup
set_option maxHeartbeats 550000
attribute [local irreducible] IsPositiveTrace.schatten

theorem point_norm {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (P : FusionBialgebra I A) (i : I) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    P.lpNorm a (point i) = P.measure i ^ a := by
  rw [← P.function_norm ha,P.integral_positive.schatten_partial (by
    rw [point_star,(point_projection i).isIdempotentElem.eq,(point_projection i).isIdempotentElem.eq])
    (point_ne_zero i) ha,point_star,point_mul,point_self,one_smul,
    ← P.measure_integral,Complex.ofReal_re]

namespace Klein
local notation "P" => weights.bialgebra

def left : G := (Multiplicative.ofAdd 1,1)
def right : G := (1,Multiplicative.ofAdd 1)

theorem x_weight : (P).weight left = 2 := by rw [weights.bialgebra_weight]; rfl
theorem y_weight : (P).weight right = 2 := by rw [weights.bialgebra_weight]; rfl
theorem xy_weight : (P).weight (left*right) = 16 := by rw [weights.bialgebra_weight]; rfl

theorem product_points : (P).convolution (point left) (point right) =
    (1/4:ℂ) • point (left*right) := by
  apply (P).fourier.injective
  rw [(P).fourier_convolution,map_smul,(P).fourier_point,(P).fourier_point,
    (P).fourier_point,x_weight,y_weight,xy_weight,smul_mul_assoc,mul_smul_comm,
    weights.bialgebra_atom,weights.bialgebra_atom,weights.bialgebra_atom,
    show (fusion G).basis left * (fusion G).basis right = _ from product left right,
    smul_smul,smul_smul]
  norm_num
  rfl

theorem product_norm {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (P).lpNorm a ((P).convolution (point left) (point right)) = 1/4 * (256:ℝ)^a := by
  rw [product_points,(P).lpNorm_smul ha,(P).point_norm _ ha,measure,xy_weight]
  norm_num

theorem interior : (P).YoungInterior (point left) (point right) := by
  refine ⟨5/6,by norm_num,5/6,by norm_num,2/3,by norm_num,by norm_num,?_⟩
  rw [product_norm (by norm_num),(P).point_norm _ (by norm_num),(P).point_norm _ (by norm_num),
    measure,measure,x_weight,y_weight,← Real.rpow_add (by norm_num),
    show (256:ℝ) = (2^2:ℝ)^4 by norm_num,← Real.rpow_natCast_mul (by norm_num),
    show (5:ℝ)/6+5/6 = ↑(4:ℕ)*(2/3)-1 by norm_num,Real.rpow_sub_one (by norm_num)]
  ring

theorem endpoint :
    (P).lpNorm 1 (point left) * (P).lpNorm 1 (point right) <
      (P).lpNorm 1 ((P).convolution (point left) (point right)) := by
  rw [product_norm (by simp),(P).lpNorm_point,(P).lpNorm_point,measure,measure,x_weight,y_weight]
  norm_num

theorem interior_counterexample :
    (P).DualYoung ∧ (∀ x y : Carrier G, x*y = y*x) ∧ ¬(P).Young 1 ∧
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ (P).YoungInterior x y ∧ ¬(P).YoungEquality x y := by
  refine ⟨dualYoung,mul_comm,?_,point left,point right,point_ne_zero _,point_ne_zero _,interior,?_⟩
  · intro h
    exact endpoint.not_ge ((h 1 1 1 (by simp) (by simp) (by simp) rfl _ _).trans_eq (one_mul _))
  intro h
  exact endpoint.ne' (h 1 (by simp) 1 (by simp) 1 (by simp) rfl)

end Klein
end CatLib.FusionBialgebra
