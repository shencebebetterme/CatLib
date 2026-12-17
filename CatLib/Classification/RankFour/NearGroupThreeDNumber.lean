/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:38:13 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.NormalForm
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Sphericalization.DimensionPairSearch
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # The d-number test for the near-group ring on the cyclic group of order three -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open Polynomial CategoryTheory

private theorem nearGroup_integer_dimension {m : ℕ} {x : ℚ} (hx : x^2=m*x+3) : m=2 := by
  have int : IsIntegral ℤ x := ⟨X^2-C (m:ℤ)*X-C 3,by monicity <;> norm_num,by simpa using sub_eq_zero.mpr (by linarith only [hx] : x^2-(m:ℚ)*x=3)⟩
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  change (b:ℚ)=x at hb
  rw [←hb] at hx
  have h : b*(b-(m:ℤ))=3 := by exact_mod_cast (show (b:ℚ)*((b:ℚ)-m)=3 by linarith only [hx])
  have dvd : b ∣ (3:ℤ) := ⟨_,h.symm⟩
  have bound := Int.le_of_dvd (by decide : 0<(3:ℤ)) dvd
  have lo := Int.le_of_dvd (by decide : 0<(3:ℤ)) (neg_dvd.mpr dvd)
  have lower : -3≤b := by omega
  interval_cases b <;> omega

/-- In a complex categorification of the near-group table on C₃,
the coefficient of the noninvertible in its own square is two or a multiple
of three. This follows from the minimal polynomial of the global FP dimension. -/
theorem nearGroup_three_dvd {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (e : Fin 4 ≃ SimpleClass C) (m : ℕ)
    (table : categoryTable ℂ e=dualPairTable m 1 0 0 0 1) : m=2 ∨ 3∣m := by
  by_cases two : m=2
  · exact Or.inl two
  right
  by_cases zero : m=0
  · simp [zero]
  let d : ℝ := ((m:ℝ)+Real.sqrt ((m:ℝ)^2+12))/2
  have ds : d^2=m*d+3 := by
    dsimp [d]
    nlinarith only [Real.sq_sqrt (show 0≤(m:ℝ)^2+12 by positivity)]
  let v : Fin 4 → ℝ := ![1,d,1,1]
  have char : (categoryTable ℂ e).DimensionCharacter v := by
    rw [table]
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · fin_cases i <;> simp [v,d,Matrix.cons_val] <;> positivity
    · fin_cases i <;> fin_cases j <;>
        norm_num [v,dualPairTable,Matrix.cons_val,Fin.sum_univ_four] <;> nlinarith only [ds]
  let D := fusionGlobalFPDim (C:=C) ℂ
  have eqD : D=3+d^2 := by
    dsimp [D]
    rw [←categoryTable_globalFPDim ℂ e,char.globalFPDim_eq,Fin.sum_univ_four]
    simp [v,Matrix.cons_val]
    ring
  let a : ℤ := (m:ℤ)^2+12
  let P : ℤ[X] := X^2-Polynomial.C a*X+Polynomial.C (3*a)
  have mon : P.Monic := by dsimp [P]; monicity <;> norm_num
  have degree : P.natDegree=2 := by dsimp [P]; compute_degree <;> norm_num
  have irr : Irreducible P := by
    apply (mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro b mem
    have rt := (mem_roots mon.ne_zero).mp mem
    change P.eval b=0 at rt
    simp [P,a] at rt
    apply two
    apply nearGroup_integer_dimension (x:=((b:ℚ)-6)/m)
    have rat : (b:ℚ)^2-((m:ℚ)^2+12)*b+3*((m:ℚ)^2+12)=0 := by exact_mod_cast rt
    field_simp [show (m:ℚ)≠0 by exact_mod_cast zero]
    linarith only [rat]
  have root : aeval (D:ℂ) P=0 := by
    simp only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    change (D:ℂ)^2-(a:ℂ)*(D:ℂ)+3*(a:ℂ)=0
    dsimp only [a]
    push_cast
    exact_mod_cast (show D^2-((m:ℝ)^2+12)*D+3*((m:ℝ)^2+12)=0 by
      rw [eqD,ds]
      linear_combination (m:ℝ)^2*ds)
  have dn : IsDNumber (D:ℂ) := IntrinsicSphericalization.globalFPDim_isDNumber
  have dvd := minpoly.isIntegrallyClosed_dvd dn.choose root
  have eq := Polynomial.eq_of_monic_of_associated (minpoly.monic dn.choose) mon
    ((minpoly.irreducible dn.choose).associated_of_dvd irr dvd)
  have crit := (isDNumber_iff_minpoly_coeff_dvd dn.choose).mp dn
  rw [eq] at crit
  have h := crit 1 (by decide) (by omega)
  rw [degree] at h
  change P.coeff 0 ^ 1 ∣ P.coeff 1 ^ 2 at h
  simp only [P,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at h
  norm_num at h
  have pos : 0<a := by dsimp [a]; positivity
  obtain ⟨k,hk⟩ := h
  have ak : a=3*k := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination hk
  have divsq : (3:ℤ)∣(m:ℤ)^2 := ⟨k-4,by dsimp [a] at ak; linarith only [ak]⟩
  exact Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) (by exact_mod_cast divsq : 3∣m^2)

end CatLib.RankFour
