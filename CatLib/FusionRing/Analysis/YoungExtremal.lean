/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:46:11 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DonohoStark
public import CatLib.LinearAlgebra.YoungEquality

/-! # Interior equality and the full Young triangle

The first two assertions of Liu–Palcoux–Wu, Theorem 6.19, agree
whenever the Young bound holds on the function algebra. The
exponents below are reciprocals, so zero denotes infinity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open WeightedLp
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "p" => P.lpNorm

def YoungInterior (x y : I → ℂ) : Prop :=
  ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ b ∈ Set.Ioo (0:ℝ) 1, ∃ r ∈ Set.Ioo (0:ℝ) 1,
    a+b = 1+r ∧ p r (P.convolution x y) = p a x * p b y

def YoungEquality (x y : I → ℂ) : Prop :=
  ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ r ∈ Set.Icc (0:ℝ) 1,
    a+b = 1+r → p r (P.convolution x y) = p a x * p b y

theorem lpNorm_smul {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (c : ℂ) (x : I → ℂ) :
    p a (c • x) = ‖c‖ * p a x := by
  rw [← P.function_norm ha,← P.function_norm ha,P.integral_positive.schatten_smul ha]

theorem normalize_one {x : I → ℂ} (n : x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ p 1 (c • x) = 1 := by
  have k : 0 < p 1 x := lp_pos P.measure_pos _ n
  exact ⟨(↑(p 1 x) : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr k.ne'),by
    rw [P.lpNorm_smul (by simp),norm_inv,Complex.norm_of_nonneg k.le,inv_mul_cancel₀ k.ne']⟩

variable {P} {x y : I → ℂ}

theorem YoungEquality.interior (h : P.YoungEquality x y) : P.YoungInterior x y :=
  ⟨3/4,by norm_num,3/4,by norm_num,1/2,by norm_num,by norm_num,
    h _ (by norm_num) _ (by norm_num) _ (by norm_num) (by norm_num)⟩

theorem YoungInterior.all (h : P.YoungInterior x y) (m : P.Young 1)
    (nx : x ≠ 0) (ny : y ≠ 0) : P.YoungEquality x y := by
  obtain ⟨a,ha,b,hb,r,hr,e,k⟩ := h
  intro a' ha' b' hb' r' hr' e'
  have q := P.kernel_marginals ((P.young_iff 1).mp m)
  exact q.young_equality P.measure_pos P.measure_pos P.measure_pos ha hb hr e nx ny
    (P.convolution_bound x y) k ha' hb' hr' e'

theorem youngEquality_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    P.YoungEquality (c • x) (d • y) ↔ P.YoungEquality x y := by
  unfold YoungEquality
  refine forall_congr' fun _ => forall_congr' fun ha => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun hr => forall_congr' fun _ => ?_
  rw [P.smul_convolution,P.convolution_smul,P.lpNorm_smul ha,P.lpNorm_smul hb,
    P.lpNorm_smul hr,P.lpNorm_smul hr,mul_mul_mul_comm ‖c‖,← mul_assoc,
    mul_right_inj' (mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hd))]

variable [FiniteDimensional ℂ A]

/-- Matching the initial projection on the left to the range on the right. -/
def Matched (P : FusionBialgebra I A) (x y : I → ℂ) : Prop :=
  P.Minimizer x ∧ P.Minimizer y ∧ P.trace_positive.rangeProj (star (P.fourier x)) =
    P.trace_positive.rangeProj (P.fourier y)

theorem matched_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    P.Matched (c • x) (d • y) ↔ P.Matched x y := by
  simp only [Matched,Minimizer,← P.function_size,map_smul,star_smul,
    P.integral_positive.size_smul hc,P.integral_positive.size_smul hd,
    P.trace_positive.size_smul hc,P.trace_positive.size_smul hd,
    P.trace_positive.range_smul (star_ne_zero.mpr hc),P.trace_positive.range_smul hd]

end CatLib.FusionBialgebra
