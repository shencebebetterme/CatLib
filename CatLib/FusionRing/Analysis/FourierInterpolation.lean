/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:00:03 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenHolder
public import CatLib.LinearAlgebra.HausdorffYoung
public import CatLib.FusionRing.Analysis.DualYoung

/-! # Hausdorff–Young and the dual Young triangle

Liu–Palcoux–Wu, Theorem 4.5 and Propositions 5.12 and 5.14.
All exponents are reciprocal. The full dual Young property is
equivalent to either endpoint under the original axioms. The
restricted range of Proposition 5.12 only needs the Fourier
endpoint estimate, characterized in `fourier_bound_iff`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option maxHeartbeats 750000
attribute [local irreducible] IsPositiveTrace.schatten
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "D" => P.dualConvolution
local notation "s" => P.trace_positive.schatten

def dualProduct : A →ₗ[ℂ] A →ₗ[ℂ] A where
  toFun x := {
    toFun := D x
    map_add' := fun y z => by simp only [dualConvolution,map_add,mul_add]
    map_smul' := fun c y => by simp only [dualConvolution,map_smul,mul_smul_comm, RingHom.id_apply] }
  map_add' := fun x y => by
    ext1 z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,dualConvolution,map_add,add_mul]
  map_smul' := fun c x => by
    ext1 z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,
      dualConvolution,map_smul,smul_mul_assoc]

variable [FiniteDimensional ℂ A] {a b r : ℝ}

theorem hausdorff_young_bound {C : ℝ} (hC : 0 ≤ C) (h : P.transform.Bound C)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : I → ℂ) :
    s (1-a) (P.fourier x) ≤ C ^ (2*a-1) * P.lpNorm a x := by
  rw [← P.function_norm (show a ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith [ha.1],ha.2⟩)]
  exact h.hausdorff_young hC ha x

theorem dual_hausdorff_young_bound {C : ℝ} (hC : 0 ≤ C) (h : P.transform.Bound C)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : A) :
    P.lpNorm (1-a) (P.dualFourier x) ≤ C ^ (2*a-1) * s a x := by
  rw [← P.function_norm (WeightedLp.compl_mem
    (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith [ha.1],ha.2⟩))]
  exact (P.dual_bound hC h).hausdorff_young hC ha x

theorem hausdorff_young (m : P.weights.Multiplicative)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : I → ℂ) :
    s (1-a) (P.fourier x) ≤ P.lpNorm a x :=
  (P.hausdorff_young_bound zero_le_one (P.bound_of_multiplicative m) ha x).trans_eq
    (by rw [Real.one_rpow,one_mul])

theorem dual_hausdorff_young (m : P.weights.Multiplicative)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (x : A) :
    P.lpNorm (1-a) (P.dualFourier x) ≤ s a x :=
  (P.dual_hausdorff_young_bound zero_le_one (P.bound_of_multiplicative m) ha x).trans_eq
    (by rw [Real.one_rpow,one_mul])

theorem dual_young_restricted (h : P.transform.Bound 1)
    (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (hb : b ∈ Set.Icc (1/2 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) (1/2)) (e : a+b = 1+r) (x y : A) :
    s r (D x y) ≤ s a x * s b y := by
  have g := TraceFourier.hausdorff_young h (a := 1-r)
    (by constructor <;> linarith [hr.1,hr.2]) (P.fourier.symm x * P.fourier.symm y)
  rw [sub_sub_cancel] at g
  refine g.trans ((P.integral_positive.product_holder (sub_nonneg.mpr ha.2)
    (sub_nonneg.mpr hb.2) (sub_le_self 1 hr.1) (by linarith) _ _).trans ?_)
  exact mul_le_mul (TraceFourier.hausdorff_young (h.inverse zero_le_one) ha x)
    (TraceFourier.hausdorff_young (h.inverse zero_le_one) hb y)
    (P.integral_positive.schatten_nonneg _ _) (P.trace_positive.schatten_nonneg _ _)

theorem dual_young_bound {K : ℝ} (hK : 0 ≤ K) (h : P.DualOne K)
    (ha : a ≤ 1) (hb : b ≤ 1) (hr : 0 ≤ r) (e : a+b = 1+r) (x y : A) :
    s r (D x y) ≤ K * (s a x * s b y) := by
  have k := (P.dual_one_iff_infty hK).mp h
  have k' : P.trace_positive.BilinearBound P.trace_positive P.trace_positive P.dualProduct 0 1 0 K :=
    fun u v => by
      change s 0 (D u v) ≤ _
      rw [P.dualConvolution_comm,mul_comm (s 0 u)]
      exact k _ _
  exact (P.trace_positive.bilinear_convex P.trace_positive P.trace_positive P.dualProduct hK).young
    h k' k ha hb hr e x y

theorem dualYoung_of_one (h : P.DualOne 1) : P.DualYoung :=
  fun _ _ _ ha hb hr e x y =>
    (P.dual_young_bound zero_le_one h ha.2 hb.2 hr.1 e x y).trans_eq (one_mul _)

theorem dual_young_iff : List.TFAE [P.DualYoung, P.DualOne 1, P.DualInfinity 1] := by
  tfae_have 1 ↔ 2 := ⟨P.dualYoung_one,P.dualYoung_of_one⟩
  tfae_have 2 ↔ 3 := P.dual_one_iff_infty zero_le_one
  tfae_finish

end CatLib.FusionBialgebra
