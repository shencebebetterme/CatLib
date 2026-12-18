/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:46:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointMass
public import CatLib.FusionRing.RankThree.Tables
public import CatLib.FusionRing.Table.PositiveCharacter
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ComputeDegree

/-! # A limit of descent using fusion rules alone

The based ring K(1,3,2,3) is already equal to its adjoint. Its positive
dimension character satisfies both eigenvector equations but fails the
desired arithmetic conclusion. This example concerns a fusion ring only.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.Obstruction
open Polynomial RankThree
set_option maxHeartbeats 900000

def table : FusionTable 3 := selfDualTable 1 3 2 3

theorem laws : table.Laws 0 id := (selfDualTable_laws ..).mpr (by decide)

theorem weights : Weights laws.basedRingData table.fpDim (fun i j k => (table i j k : ℝ)) where
  nonzero i := (laws.fpDim_dimensionCharacter.positive i).ne'
  support a i j h := by
    change laws.basedRingData.coeff a i j ≠ 0
    rw [laws.basedRingData_coeff]
    exact_mod_cast h
  row a i := (laws.fpDim_dimensionCharacter.map_mul a i).symm
  col a j := by
    have sym : ∀ a i j, table a i j = table a j i := by decide
    simp_rw [fun i => sym a i j]
    exact (laws.fpDim_dimensionCharacter.map_mul a j).symm

theorem fixed : laws.basedRingData.adjointSupport Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  refine BasedRingData.Generated.of_mem ⟨1,trivial,?_⟩
  change laws.basedRingData.coeff 1 1 i ≠ 0
  rw [laws.basedRingData_coeff]
  fin_cases i <;> decide

private theorem obstruction (q : ℝ) (h : (3*q)^3 - 37*(3*q)^2 + 2889 = 0) :
    ¬ IsIntegral ℤ q := by
  intro hi
  let P : ℤ[X] := X^3 - C 37 * X^2 + C 2889
  have mon : P.Monic := by dsimp [P]; monicity <;> norm_num
  have deg : P.natDegree = 3 := by dsimp [P]; compute_degree <;> norm_num
  have irr : Irreducible P := by
    apply (mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro b mem
    have rt := (mem_roots mon.ne_zero).mp mem
    change P.eval b = 0 at rt
    simp [P] at rt
    have bad : ∀ a : ZMod 2, a^3 - 37*a^2 + 2889 ≠ 0 := by decide
    apply bad (b : ZMod 2)
    exact_mod_cast congrArg (Int.castRingHom (ZMod 2)) rt
  have root : aeval ((3 : ℤ) • q) P = 0 := by
    simp only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    norm_num [zsmul_eq_mul]
    exact h
  have it : IsIntegral ℤ ((3 : ℤ) • q) := ⟨P,mon,root⟩
  have dvd := minpoly.isIntegrallyClosed_dvd it root
  have eq := Polynomial.eq_of_monic_of_associated (minpoly.monic it) mon
    ((minpoly.irreducible it).associated_of_dvd irr dvd)
  rw [IsIntegrallyClosed.minpoly_smul (by decide : (3 : ℤ) ≠ 0) hi] at eq
  have n := congrArg natDegree eq
  rw [natDegree_scaleRoots,deg] at n
  have z := congrArg (fun f : ℤ[X] => f.coeff 2) eq
  simp [coeff_scaleRoots,n,P,coeff_X_pow] at z
  omega

/-- Even the square of the Frobenius quotient is not integral. -/
theorem failure : ¬ IsIntegral ℤ (table.globalFPDim ^ 2 / table.fpDim 1 ^ 2) := by
  let x := table.fpDim 1
  let y := table.fpDim 2
  have nx : x ≠ 0 := weights.nonzero 1
  have h := laws.fpDim_dimensionCharacter
  have unit : table.fpDim 0 = 1 := by
    apply mul_right_cancel₀ nx
    rw [one_mul]
    simpa [Fin.sum_univ_three,table,selfDualTable,x] using h.map_mul 0 1
  have a : x*x = 1+2*x+y := by
    have e := h.map_mul 1 1
    rw [Fin.sum_univ_three,unit] at e
    simpa [table,selfDualTable,x,y] using e
  have b : x*y = x+3*y := by
    simpa [Fin.sum_univ_three,table,selfDualTable,x,y] using h.map_mul 1 2
  have rel : x^3-5*x^2+4*x+3 = 0 := by linear_combination (x-3)*a + b
  have eq : 3*(table.globalFPDim / x) = x^2+7*x-5 := by
    rw [FusionTable.globalFPDim,Fin.sum_univ_three,unit]
    change 3*((1^2+x^2+y^2)/x) = _
    rw [show y = x^2-2*x-1 by linarith only [a]]
    field_simp
    linear_combination (3*x+2)*rel
  rw [← div_pow]
  intro hi
  apply obstruction (table.globalFPDim / x) _ (IsIntegral.of_pow (by decide : 0 < 2) hi)
  rw [eq]
  linear_combination (x^3+26*x^2+221*x+613)*rel

/-- No step of the orbit descent reduces this table. -/
theorem full (n : ℕ) (x : Fin 3) :
    orbit laws.basedRingData (laws.basedRingData.upperCentralSeries n) x = Set.univ := by
  have h : laws.basedRingData.upperCentralSeries n = Set.univ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [BasedRingData.upperCentralSeries,ih,fixed]
  rw [h,full_orbit laws.basedRingData_isFusion.2]

/-- The same obstruction with complex scalars, as in the intrinsic statement. -/
theorem failure_complex :
    ¬ IsIntegral ℤ ((table.globalFPDim : ℂ) ^ 2 / (table.fpDim 1 : ℂ) ^ 2) := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_div]
  intro h
  exact failure ((isIntegral_algebraMap_iff (B := ℂ)).mp h)

end CatLib.Frobenius.Tower.Obstruction
