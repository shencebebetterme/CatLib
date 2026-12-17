/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:51:08 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicActualNorm
public import Mathlib.Algebra.Ring.Int.Parity

/-! # The cubic reciprocal-square estimate of Lemma 8.3 -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour

/-- The three cubic reciprocal coordinates have at least half of the square
of their total mass. The case of complementary codegree three uses that
the cubic cannot have the rational codegree as a root. -/
theorem cubic_reciprocal_square_bound {r A s : ℕ} (hr : 3≤r) (sp : 0<s)
    (v : Fin 3 → ℝ) (pos : ∀ i,0<v i) (inj : Function.Injective v) (irr : ∀ i,v i≠r)
    (tr : (∑ i,v i)=(r:ℝ)*A) (norm : (∏ i,v i)=(r:ℝ)^3*s^2)
    (recip : 1/(r:ℝ)+∑ i,(v i)⁻¹=1) :
    (1-1/(r:ℝ))^2/2 ≤ ∑ i,(v i)⁻¹^2 := by
  let k := r-1
  let x (i) := (r:ℝ)/v i
  let n := (s:ℝ)^2
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have np : 0<n := by dsimp [n];positivity
  have kq : (k:ℝ)=(r:ℝ)-1 := by dsimp [k]; exact_mod_cast (Nat.cast_sub (R:=ℤ) (by omega : 1≤r))
  have xp i : 0<x i := div_pos rp (pos i)
  have xi : Function.Injective x := by
    intro i j e
    exact inj (mul_left_cancel₀ rp.ne' ((div_eq_div_iff (pos i).ne' (pos j).ne').mp e).symm)
  have sum : x 0+x 1+x 2=(k:ℝ) := by
    rw [Fin.sum_univ_three] at recip
    calc
      _ = (r:ℝ)*((v 0)⁻¹+(v 1)⁻¹+(v 2)⁻¹) := by dsimp [x];ring
      _ = _ := by
        rw [show (v 0)⁻¹+(v 1)⁻¹+(v 2)⁻¹=1-1/(r:ℝ) by linarith only [recip],kq]
        field_simp
  rw [Fin.sum_univ_three] at tr
  rw [Fin.prod_univ_three] at norm
  have pair : n*(x 0*x 1+x 1*x 2+x 2*x 0)=(A:ℝ) := by
    dsimp [x,n]
    field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne']
    linear_combination (r:ℝ)^2*(s:ℝ)^2*tr-(A:ℝ)*norm
  have prod : n*(x 0*x 1*x 2)=1 := by
    dsimp [x,n]
    field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne']
    linear_combination -norm
  have schur := cubic_strict_schur (xp 0) (xp 1) (xp 2)
    (xi.ne (by decide : (0:Fin 3)≠1)) (xi.ne (by decide : (1:Fin 3)≠2)) (xi.ne (by decide : (0:Fin 3)≠2))
  have strict : 4*(k:ℝ)*A<(k:ℝ)^3*n+9 := calc
    _ = n*(4*(x 0+x 1+x 2)*(x 0*x 1+x 1*x 2+x 2*x 0)) := by rw [sum,←pair];ring
    _ < n*((x 0+x 1+x 2)^3+9*x 0*x 1*x 2) := mul_lt_mul_of_pos_left schur np
    _ = _ := by rw [sum];linear_combination 9*prod
  have bound : 4*A≤k^2*s^2 := by
    have strict' : 4*(k:ℤ)*A<(k:ℤ)^3*s^2+9 := by dsimp [n] at strict; exact_mod_cast strict
    by_contra! big
    have large : ((k:ℤ)*s)^2<4*A := by rw [mul_pow];exact_mod_cast big
    have gap : ((k:ℤ)*s)^2+3≤4*A := by
      have mod := Int.sq_emod_four ((k:ℤ)*s)
      omega
    by_cases small : k=2
    · rw [small] at strict' large
      have max : (A:ℤ)=(s:ℤ)^2+1 := by
        norm_num at strict' large
        nlinarith only [strict',large]
      have max' : (A:ℝ)=n+1 := by dsimp [n];exact_mod_cast max
      have e : n*(1-x 0)*(1-x 1)*(1-x 2)=0 := by
        rw [small] at sum
        norm_num at sum
        linear_combination n*(sum).symm + (pair.trans max') - prod
      have nx (i) : 1-x i≠0 := by
        intro eq
        exact irr i ((div_eq_one_iff_eq (pos i).ne').mp (sub_eq_zero.mp eq).symm).symm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero np.ne' (nx 0)) (nx 1)) (nx 2) e
    · have three : (3:ℤ)≤k := by dsimp [k] at *;omega
      have inequality := mul_le_mul_of_nonneg_left gap (show (0:ℤ)≤k by positivity)
      nlinarith only [inequality,strict',three]
  have quad : 4*(x 0*x 1+x 1*x 2+x 2*x 0)≤(k:ℝ)^2 := by
    apply (mul_le_mul_iff_of_pos_left np).mp
    have br : 4*(A:ℝ)≤(k:ℝ)^2*n := by dsimp [n];exact_mod_cast bound
    linear_combination br+4*pair
  have sq : (k:ℝ)^2/2 ≤ ∑ i,x i^2 := by
    rw [←sum] at quad ⊢
    rw [Fin.sum_univ_three]
    linarith only [quad]
  calc
    _ = (r:ℝ)⁻¹^2*((k:ℝ)^2/2) := by rw [kq];field_simp
    _ ≤ (r:ℝ)⁻¹^2*∑ i,x i^2 := mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [x];field_simp

/-- The comparison in (8.9) for a normalized cubic codegree orbit. -/
theorem Parameters.CubicFrame.reciprocal_square_lower {P : Parameters} {d : Fin 4 → ℂ}
    (F : Parameters.CubicFrame P d) (char : P.IsCharacter d)
    (gen : IntermediateField.adjoin ℚ {∑ i,d i^2}=IntermediateField.adjoin ℚ (Set.range d))
    (data : F.HasNormalizedCodegree (∑ i,d i^2)) (large : 3≤(∑ i,F.r i^2).natAbs) :
    let r := (∑ i,F.r i^2).natAbs
    let v (i : Fin 3) := (F.τ i (∑ j,d j^2)).re
    (1-1/(r:ℝ))^2/2 ≤ ∑ i,(v i)⁻¹^2 := by
  obtain ⟨_,pos,inj,recip,irr⟩ := F.conjugate_codegrees char gen
  obtain ⟨A,s,_,sp,tr,norm,_⟩ := data
  exact cubic_reciprocal_square_bound large sp _ pos inj irr tr norm recip

end CatLib.RankFour
