/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:23:43 +08:00
-/
module

public import CatLib.NumberTheory.FortiethRootBound

/-! # Eighteen roots of unity at the quadratic twist endpoint -/

@[expose] public section
namespace CatLib
open scoped BigOperators

/-- If eighteen roots of unity sum to −2−2√10, any expression
a+b√10 for the sum of their squares has rational coefficient a=2.
This holds with either choice of the square root. -/
theorem eighteen_roots_squared_trace (ξ : Fin 18 → ℂ) (torsion : ∀ i, IsOfFinOrder (ξ i))
    (r : ℂ) (hr : r^2=10) (sum : ∑ i,ξ i= -2-2*r)
    (a b : ℚ) (squares : ∑ i,(ξ i)^2=(a:ℂ)+(b:ℂ)*r) : a=2 := by
  classical
  obtain ⟨f,t,f1,fr,t1,tr,bound,sat⟩ := FortiethRootBound.extremal_functionals r hr
  let n := ∏ i,orderOf (ξ i)
  have pos : 0<n := Finset.prod_pos (fun i _ => (torsion i).orderOf_pos)
  have orders (i : Fin 18) : (ξ i)^(40*n)=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => orderOf (ξ j)) (Finset.mem_univ i)) _
  obtain ⟨g,fix,le,force⟩ := CyclotomicProjection.extend_bound (by decide : 0<40) (by decide) f bound pos
  have g1 : g 1= -1 := (fix 1 (one_pow _)).trans f1
  have gr : g r= -8 := (FortiethRootBound.agree_on_radical r hr g f fix).trans fr
  have form : (-2-2*r:ℂ)=(-2:ℚ) • (1:ℂ) - (2:ℚ) • r := by simp [Algebra.smul_def]
  have total := congrArg g sum
  rw [map_sum,form,map_sub,map_smul,map_smul,g1,gr] at total
  have ones : ∀ i : Fin 18, g (ξ i)=1 := by
    have eq : ∑ i,g (ξ i)=∑ _i : Fin 18,(1:ℚ) := by norm_num at total ⊢; exact total
    exact fun i => (Finset.sum_eq_sum_iff_of_le fun j _ => (abs_le.mp (le (ξ j) (orders j))).2).mp eq i (Finset.mem_univ i)
  have sq (i : Fin 18) : t ((ξ i)^2)= -t (ξ i) := by
    have forty := force _ (orders i) (ones i)
    exact sat _ forty ((fix _ forty).symm.trans (ones i))
  have tfirst := congrArg t sum
  rw [map_sum,form,map_sub,map_smul,map_smul,t1,tr] at tfirst
  have tsecond := congrArg t squares
  have form' : (a:ℂ)+(b:ℂ)*r=a • (1:ℂ)+b • r := by simp [Algebra.smul_def]
  rw [map_sum,form',map_add,map_smul,map_smul,t1,tr] at tsecond
  simp only [sq,Finset.sum_neg_distrib,tfirst,smul_eq_mul] at tsecond
  linarith

end CatLib
