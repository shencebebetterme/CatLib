/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PrincipalSeven

/-! # The index and the two distinguished vertices of the principal graph

The incidence Gram identifies the column for the depth-two vertex.
Its positive eigenvector recovers the dimensions of all even vertices,
including the endpoints of the two horizontal paths in §§5 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Principal
open CategoryTheory MonoidalCategory
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def weights : Fin 7 → ℝ :=
  ![1,8+12*φ,1+3*φ,1+3*φ,3+6*φ,2+3*φ,2+3*φ]

private theorem eigen (i : Fin 7) :
    weights i * (1 + 3*φ) = ∑ j, (B i j : ℝ) * weights j := by
  fin_cases i <;> norm_num [B,weights,Fin.sum_univ_succ] <;> nlinarith [Real.goldenRatio_sq]

private theorem unique (d : Fin 7 → ℝ) (unit : d 0 = 1) (pos : ∀ i, 0 < d i)
    (h : ∀ i, d i * d 2 = ∑ j, (B i j : ℝ) * d j) : d = weights := by
  have hs : ∀ i j, B i j = B j i := by decide +kernel
  have t : 0 < ∑ i, weights i * d i := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply mul_pos _ (pos i)
    have := Real.goldenRatio_pos
    fin_cases i <;> norm_num [weights] <;> linarith
  have delta : d 2 = 1 + 3*φ := by
    apply mul_left_cancel₀ t.ne'
    simp only [Finset.sum_mul,mul_assoc,h,Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext i
      rw [← mul_assoc,mul_comm (weights i),mul_assoc, eigen,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]; ring
  let z (i : Fin 7) := d i - weights i
  have eq (i : Fin 7) : z i * (1+3*φ) = ∑ j, (B i j : ℝ) * z j := by
    simp only [z,sub_mul,mul_sub,Finset.sum_sub_distrib,← h,← eigen,delta]
  have z0 : z 0 = 0 := by simp [z,unit,weights]
  have z2 : z 2 = 0 := by simp [z,delta,weights]
  have z1 : z 1 = 0 := by
    have a := eq 2
    norm_num [B,Fin.sum_univ_succ,z0,z2] at a
    exact a.symm
  have pair (x y : ℝ) (f : x * (1+3*φ) = y) (g : y * (1+3*φ) = x + y) :
      x = 0 ∧ y = 0 := by
    have q : (1+3*φ)^2 - (1+3*φ) - 1 ≠ 0 := by
      nlinarith [Real.one_lt_goldenRatio,Real.goldenRatio_sq]
    have e : x = 0 := by
      apply mul_left_cancel₀ q
      linear_combination (3*φ) * f + g
    exact ⟨e,by rw [← f,e,zero_mul]⟩
  have a := eq 3
  have b := eq 5
  have c := eq 6
  have e := eq 4
  norm_num [B,Fin.sum_univ_succ,z1] at a b c e
  obtain ⟨z3,z5⟩ := pair _ _ a b
  obtain ⟨z6,z4⟩ := pair _ _ c (e.trans (add_comm _ _))
  funext i
  apply sub_eq_zero.mp
  change z i = 0
  fin_cases i <;> assumption

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)

theorem dim (i : Fin 7) : fusionFPDim ℂ (P.e i).rep = weights i := by
  let := SimpleClass.fintype ℂ A.carrier
  have law := categoryTable_laws ℂ P.e
  rw [← P.unit,P.e.symm_apply_apply] at law
  have h := law.fpDim_dimensionCharacter
  rw [← categoryTable_fpDim ℂ P.e]
  refine congrFun (unique _ ?_ h.positive ?_) i
  · rw [categoryTable_fpDim,P.unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  intro j
  rw [h.map_mul]
  simp only [← P.column, Int.cast_natCast]

/-- The dimension of the internal end of the minimum odd generator. -/
theorem index : ∑ i, (graph i 0 : ℝ) * fusionFPDim ℂ (P.e i).rep = φ ^ 4 := by
  simp only [P.dim]
  norm_num [graph,weights,Fin.sum_univ_succ]
  linear_combination -(φ^2+φ+2)*Real.goldenRatio_sq

theorem largest (i : SimpleClass A.carrier) (h : fusionFPDim ℂ i.rep = 8 + 12*φ) :
    i = P.e 1 := by
  obtain ⟨j,rfl⟩ := P.e.surjective i
  rw [P.dim] at h
  fin_cases j <;> norm_num [weights] at h ⊢ <;> linarith [Real.goldenRatio_pos]

theorem fifth (i : SimpleClass A.carrier) (h : fusionFPDim ℂ i.rep = 3 + 6*φ) :
    i = P.e 4 := by
  obtain ⟨j,rfl⟩ := P.e.surjective i
  rw [P.dim] at h
  fin_cases j <;> norm_num [weights] at h ⊢ <;> linarith [Real.goldenRatio_pos]

end CatLib.MoritaClassification.Principal
