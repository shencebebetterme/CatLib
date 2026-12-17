/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FieldTest
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.DivisorKeys

/-! # Ostrik's coefficient criterion for the rank-four factor test -/
@[expose] public section
noncomputable section
namespace Papers.Rank4.Factor
open Polynomial

/-- Interpret the descending coefficients used by the census as a monic polynomial. -/
def polynomial : Factor → ℤ[X]
  | .lin a => X + C a
  | .quad a b => X^2 + C a * X + C b
  | .cub a b c => X^3 + C a * X^2 + C b * X + C c
  | .quart q => q.polynomial

def degree : Factor → ℕ
  | .lin _ => 1
  | .quad .. => 2
  | .cub .. => 3
  | .quart _ => 4

theorem monic (F : Factor) : F.polynomial.Monic := by
  cases F with
  | lin a => exact monic_X_add_C a
  | quad a b => change (X^2+C a*X+C b).Monic; monicity <;> norm_num
  | cub a b c => change (X^3+C a*X^2+C b*X+C c).Monic; monicity <;> norm_num
  | quart q => exact q.monic

@[simp] theorem natDegree (F : Factor) : F.polynomial.natDegree = F.degree := by
  cases F with
  | lin a => exact natDegree_X_add_C a
  | quad a b => change (X^2+C a*X+C b).natDegree=2; compute_degree <;> norm_num
  | cub a b c => change (X^3+C a*X^2+C b*X+C c).natDegree=3; compute_degree <;> norm_num
  | quart q => exact q.natDegree

private theorem forall_le_succ {P : ℕ → Prop} (n : ℕ) :
    (∀ i ≤ n+1,P i) ↔ (∀ i ≤ n,P i) ∧ P (n+1) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h _ le_rfl⟩
  · rintro ⟨h,hs⟩ i hi
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact h _ (by omega)
    · exact hs

/-- The executable test checks every coefficient divisibility, including the
second and third powers of the constant coefficient in degree four. -/
theorem dNumber_iff_coeff_dvd (F : Factor) :
    F.dNumber = true ↔ ∀ i ≤ F.polynomial.natDegree,
      F.polynomial.coeff 0 ^ i ∣ F.polynomial.coeff (F.polynomial.natDegree-i) ^ F.polynomial.natDegree := by
  rw [F.natDegree]
  have cc (z : ℤ) (k : ℕ) (hk : k ≠ 0) : ((z : ℤ[X]).coeff k) = 0 := by
    rw [←map_intCast (C : ℤ →+* ℤ[X]) z,coeff_C]
    simp [hk]
  cases F <;>
    simp [degree,dNumber,polynomial,Coefficients.polynomial,
      forall_le_succ 3,forall_le_succ 2,forall_le_succ 1,forall_le_succ 0,
      cc,coeff_X_pow,coeff_X,and_assoc]

/-- The ascending-index formulation ranges over every natural index. For
indices above the degree the power of the constant coefficient is zero. -/
theorem dNumber_iff_coeff_dvd_all (F : Factor) :
    F.dNumber = true ↔ ∀ k, F.polynomial.coeff 0 ^ (F.polynomial.natDegree-k) ∣
      F.polynomial.coeff k ^ F.polynomial.natDegree := by
  rw [dNumber_iff_coeff_dvd]
  constructor
  · intro h k
    by_cases hk : k ≤ F.polynomial.natDegree
    · simpa only [Nat.sub_sub_self hk] using h _ (Nat.sub_le F.polynomial.natDegree k)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk),pow_zero]; exact one_dvd _
  · intro h i hi
    simpa only [Nat.sub_sub_self hi] using h (F.polynomial.natDegree-i)

/-- Every monic integral polynomial of positive degree at most four occurs
among the coefficient encodings, with its own coefficients. -/
theorem exists_polynomial {p : ℤ[X]} (mon : p.Monic) (pos : 0<p.natDegree)
    (bound : p.natDegree≤4) : ∃ F : Factor, F.polynomial=p := by
  have repr := p.as_sum_range_C_mul_X_pow' (n:=p.natDegree+1) (by omega)
  have lead := mon.coeff_natDegree
  have cases : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4 := by omega
  rcases cases with e|e|e|e
  · refine ⟨.lin (p.coeff 0),?_⟩
    rw [e] at repr lead
    conv_rhs => rw [repr]
    simp [polynomial,Finset.sum_range_succ,lead,add_comm]
  · refine ⟨.quad (p.coeff 1) (p.coeff 0),?_⟩
    rw [e] at repr lead
    conv_rhs => rw [repr]
    simp [polynomial,Finset.sum_range_succ,lead]
    ring
  · refine ⟨.cub (p.coeff 2) (p.coeff 1) (p.coeff 0),?_⟩
    rw [e] at repr lead
    conv_rhs => rw [repr]
    simp [polynomial,Finset.sum_range_succ,lead]
    ring
  · refine ⟨.quart ⟨p.coeff 3,p.coeff 2,p.coeff 1,p.coeff 0⟩,?_⟩
    rw [e] at repr lead
    conv_rhs => rw [repr]
    simp [polynomial,Coefficients.polynomial,Finset.sum_range_succ,lead]
    ring

end Papers.Rank4.Factor
