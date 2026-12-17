/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:04:27 +08:00
-/
module

public import CatLib.Classification.RankFour.ExceptionalPivotalBound
public import CatLib.Classification.RankFour.ExceptionalCharacterOrbits

/-! # Arithmetic of the exceptional pair of real quadratic codegrees -/

@[expose] public section
namespace CatLib.RankFour.Exceptional

/-- The ratio of corresponding codegrees is an integral element of the
quadratic field. Its norm is positive and its trace is integral. -/
theorem ordered_quadratic_bound {D d H h : ℝ}
    (Dp : 0<D) (dp : 0<d) (Hp : 0<H) (hp : 0<h) (order : h≤H) (strict : H<D)
    (recip : D⁻¹+d⁻¹+H⁻¹+h⁻¹=1)
    (moment : 2*((D⁻¹)^2+(d⁻¹)^2+(H⁻¹)^2+(h⁻¹)^2)≤1+H⁻¹)
    (int : IsIntegral ℤ ((H/D:ℝ):ℂ)) (int' : IsIntegral ℤ ((h/d:ℝ):ℂ))
    (pair : ∀ σ : G,
      (σ (D:ℂ)=(D:ℂ) ∧ σ (d:ℂ)=(d:ℂ) ∧ σ (H:ℂ)=(H:ℂ) ∧ σ (h:ℂ)=(h:ℂ)) ∨
      (σ (D:ℂ)=(d:ℂ) ∧ σ (d:ℂ)=(D:ℂ) ∧ σ (H:ℂ)=(h:ℂ) ∧ σ (h:ℂ)=(H:ℂ))) :
    D<576 := by
  have ⟨⟨t,ht⟩,⟨n,hn⟩⟩ := integral_pair int int' (fun σ => by
    rcases pair σ with z|z
    · left; simp only [Complex.ofReal_div,map_div₀,z.1,z.2.1,z.2.2.1,z.2.2.2,and_self]
    · right; simp only [Complex.ofReal_div,map_div₀,z.1,z.2.1,z.2.2.1,z.2.2.2,and_self])
  have nval : (n:ℝ)=(H/D)*(h/d) := by exact_mod_cast hn
  have pos : 0<(n:ℝ) := nval ▸ mul_pos (div_pos Hp Dp) (div_pos hp dp)
  have pos' : 0<n := by exact_mod_cast pos
  have one : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by omega)
  rw [nval,div_mul_div_comm] at one
  have mass : D*d≤H*h := (one_le_div (mul_pos Dp dp)).mp one
  have traces : (t:ℝ)=D⁻¹/H⁻¹+d⁻¹/h⁻¹ := by
    have ht' : (t:ℝ)=H/D+h/d := by exact_mod_cast ht
    rw [ht']; simp [div_eq_mul_inv,mul_comm]
  have inv := exceptional_reciprocal_bound (inv_pos.mpr Dp) (inv_pos.mpr dp)
    (inv_pos.mpr Hp) (inv_pos.mpr hp)
    (by linarith only [recip,inv_pos.mpr Dp,inv_pos.mpr Hp,inv_pos.mpr hp])
    ((inv_lt_inv₀ Dp Hp).mpr strict) ((inv_le_inv₀ Hp hp).mpr order)
    (by simpa only [←mul_inv_rev,mul_comm h H,mul_comm d D] using
          (inv_le_inv₀ (mul_pos Hp hp) (mul_pos Dp dp)).mpr mass)
    ⟨t,traces⟩ recip (by linarith only [moment])
  rwa [one_div,inv_lt_inv₀ (by norm_num) Dp] at inv

end CatLib.RankFour.Exceptional
