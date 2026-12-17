/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticCharacters

/-! # Reciprocal sum and ordinary trace for three distinct signed characters -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open Matrix
open scoped Matrix
variable {k l m n : ℤ} (R : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ i, SignedCharacter k l m n (R i))
    (inj : Function.Injective R) (nz : ∀ i, R i ⬝ᵥ R i ≠ 0)

include h inj nz in
private theorem normalized_columns (j : Fin 3) :
    ∑ i, R i j / (R i ⬝ᵥ R i) = if j=0 then 1 else 0 := by
  classical
  let D (i : Fin 3) := R i ⬝ᵥ R i
  let B := R.transpose * diagonal (fun i => (D i)⁻¹)
  have hb (u i : Fin 3) : B u i = R i u * (D i)⁻¹ := Matrix.mul_diagonal _ _ _ _
  have inv₁ : R * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hb,←mul_assoc]
    rw [←Finset.sum_mul]
    change (R i ⬝ᵥ R j) * _ = _
    by_cases eq : i = j
    · subst j
      simp [D,nz]
    · have orth := Parameters.rankThreeCharacter_orthogonal (h i).unit (h i).xx (h i).yy (h i).xy
          (h j).unit (h j).xx (h j).yy (h j).xy (fun c => eq (inj c))
      rw [orth]
      simp [eq]
  have inv₂ : B*R = 1 := mul_eq_one_comm.mp inv₁
  have result := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 j) inv₂
  simp only [Matrix.mul_apply,hb,show ∀ i, R i 0 = 1 from fun i => (h i).unit,one_mul] at result
  simpa [D,div_eq_mul_inv,mul_comm,Matrix.one_apply,eq_comm] using result

include h inj nz in
/-- The normalized character idempotents resolve the identity; their codegrees
have reciprocal sum one, and their ordinary sum is the signed Casimir trace. -/
theorem codegree_rows :
    (∑ i, (R i ⬝ᵥ R i)⁻¹) = 1 ∧
    (∑ i, R i ⬝ᵥ R i) = ((9+(l+m)^2+(k+n)^2 : ℤ):ℂ) := by
  have cols := normalized_columns R h inj nz
  constructor
  · simpa [show ∀ i, R i 0 = 1 from fun i => (h i).unit] using cols 0
  let d (i : Fin 3) := R i ⬝ᵥ R i
  let s : ℤ := l+m
  let t : ℤ := k+n
  let B : ℤ := 9+s^2+t^2
  let U : ℤ := 6*s+s^2*m+t^2*l+2*s*t*k
  let V : ℤ := 6*t+s^2*k+t^2*n+2*s*t*l
  have expansion (i : Fin 3) :
      d i = (B:ℂ)*(R i 0/d i)+(U:ℂ)*(R i 1/d i)+(V:ℂ)*(R i 2/d i) := by
    have cas : d i = 3+(s:ℂ)*R i 1+(t:ℂ)*R i 2 := by
      simp only [d,dotProduct,Fin.sum_univ_three,(h i).unit,one_mul,s,t,Int.cast_add]
      linear_combination (h i).xx+(h i).yy
    have sq : (d i)^2 = (B:ℂ)+(U:ℂ)*R i 1+(V:ℂ)*R i 2 := by
      rw [cas]
      dsimp only [B,U,V]
      push_cast
      linear_combination (s:ℂ)^2*(h i).xx+(t:ℂ)^2*(h i).yy+2*(s:ℂ)*t*(h i).xy
    rw [(h i).unit]
    field_simp [show d i ≠ 0 from nz i]
    linear_combination sq
  change (∑ i, d i) = (B:ℂ)
  calc
    _ = ∑ i, ((B:ℂ)*(R i 0/d i)+(U:ℂ)*(R i 1/d i)+(V:ℂ)*(R i 2/d i)) := Finset.sum_congr rfl fun i _ => expansion i
    _ = _ := by simp [Finset.sum_add_distrib,←Finset.mul_sum,d,cols]

end CatLib.RankThree
