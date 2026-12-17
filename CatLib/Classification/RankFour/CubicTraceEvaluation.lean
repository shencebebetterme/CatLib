/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:48:30 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicTrace

/-! # Evaluation of the cubic trace on an arbitrary restricted object -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open IntermediateField Matrix
open scoped Classical IntermediateField

/-- The Frobenius column identity of any particular cubic frame. -/
theorem CubicFrame.embedding_sum {P : Parameters} {d : Fin 4 → ℂ} (F : CubicFrame P d) (j : Fin 4) :
    ∑ i,F.τ i (d j/(∑ l,d l^2)) =
      (if j=0 then (1:ℂ) else 0) - (F.r j:ℂ)/(∑ l,(F.r l:ℂ)^2) := by
  have col := character_weighted_columns 0 (cubicCharacterMatrix F.r F.τ d) F.unit
    (cubicCodegrees F.r F.τ d) F.diag F.nz F.orthogonal j
  rw [Fin.sum_univ_succ] at col
  simp only [cubicCharacterMatrix,cubicCodegrees,Fin.cons_zero,Fin.cons_succ] at col
  simp only [map_div₀]
  linear_combination col

/-- Integral combinations of the simple dimensions can be traced in any
identified copy of their cubic field. The rational correction is the
integer-valued character of the same frame. -/
theorem CubicFrame.restriction_trace {P : Parameters} {d : Fin 4 → ℂ}
    (F : CubicFrame P d) (K : IntermediateField ℚ ℂ) (gen : adjoin ℚ (Set.range d)=K)
    (deg : Module.finrank ℚ K=3)
    (w : Fin 4 → ℤ) (v : K) (eval : (v:ℂ)=(∑ j,(w j:ℂ)*d j)/(∑ l,d l^2)) :
    ((Algebra.trace ℚ K v:ℚ):ℂ) =
      (w 0:ℂ) - (∑ j,(w j:ℂ)*F.r j)/(∑ l,(F.r l:ℂ)^2) := by
  subst K
  let K := adjoin ℚ (Set.range d)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [deg];decide)
  have tr : ((Algebra.trace ℚ K v:ℚ):ℂ)=∑ i,F.τ i (v:ℂ) := by
    change algebraMap ℚ ℂ (Algebra.trace ℚ K v)=_
    exact (trace_eq_sum_embeddings ℂ (x:=v)).trans
      ((F.σ.sum_comp (fun φ => φ v)).symm.trans (Finset.sum_congr rfl fun i _ => (F.lift_eq i v).symm))
  rw [tr,eval,Finset.sum_div]
  simp only [mul_div_assoc,map_sum,map_mul,map_intCast]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,F.embedding_sum,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,←mul_div_assoc,←Finset.sum_div]

end CatLib.RankFour.Parameters
