/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:42:03 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralRestrictions
public import CatLib.NumberTheory.ComplexAutomorphism

/-! # Quadratic symmetry of the restriction coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open Row

/-- A field automorphism interchanging the two roots of `d² = 3+6d`. -/
theorem swap_heavy : ∃ σ : ℂ ≃+* ℂ, σ (heavyDim : ℂ) = 6 - heavyDim := by
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (irrational_sqrt_natCast_iff (n := 3)).mpr (by norm_num)
  have ne : (Real.sqrt 3 : ℂ) ∉ Set.range (algebraMap ℚ ℂ) := by
    rintro ⟨q,hq⟩
    apply irr
    exact ⟨q,by simpa using congrArg Complex.re hq⟩
  obtain ⟨σ,hσ⟩ := Complex.exists_ringEquiv_apply_ne ne
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs := congrArg σ h
  rw [map_pow,map_ofNat] at hs
  have s := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans h.symm)).resolve_left hσ
  refine ⟨σ,?_⟩
  unfold heavyDim
  push_cast
  rw [map_add,map_mul,map_ofNat,map_ofNat,s]
  ring

theorem coordinates {a b c d : ℤ} (h : (a : ℂ) + b * heavyDim = c + d * (heavyDim : ℂ)) :
    a = c ∧ b = d := by
  obtain ⟨σ,s⟩ := swap_heavy
  have x := congrArg σ h
  simp only [map_add,map_intCast,map_mul,s] at x
  have ne : (2 : ℂ) * heavyDim - 6 ≠ 0 := by
    have p : (2 : ℝ) * heavyDim - 6 ≠ 0 := by linarith [heavyDim_gt]
    exact_mod_cast p
  have t : ((b : ℂ) - d) * (2 * heavyDim - 6) = 0 := by linear_combination h - x
  have bd : b = d := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right ne)
  subst d
  exact ⟨by exact_mod_cast add_right_cancel h,rfl⟩

theorem size_coordinates {r : Row} {m : ℕ} (h : size r = m * (1 + heavyDim)) :
    light r = m ∧ heavy r = m := by
  have e : (light r : ℂ) + heavy r * (heavyDim : ℂ) = m + m * (heavyDim : ℂ) := by
    exact_mod_cast (show (light r : ℝ) + heavy r * heavyDim = m + m * heavyDim from
      h.trans (by ring))
  exact_mod_cast coordinates (a := light r) (b := heavy r) (c := m) (d := m) (by exact_mod_cast e)

private theorem conjugate_size (σ : ℂ ≃+* ℂ) (s : σ (heavyDim : ℂ) = 6 - heavyDim)
    (r : Row) : σ ((size r / mass : ℝ) : ℂ) * mass =
      (light r : ℂ) + (2 * light r - heavy r) * (heavyDim : ℂ) := by
  have d : (heavyDim : ℂ)^2 = 3 + 6 * (heavyDim : ℂ) := by exact_mod_cast heavyDim_sq
  have nz : σ (mass : ℂ) ≠ 0 :=
    (map_ne_zero σ).mpr (by exact_mod_cast (show mass ≠ 0 by unfold mass; linarith [heavyDim_gt]))
  have m : (mass : ℂ) = (1 + 2 * (heavyDim : ℂ)) * σ (mass : ℂ) := by
    unfold mass
    push_cast
    simp only [map_mul,map_add,map_one,map_ofNat,s]
    linear_combination 24 * d
  conv_lhs => rhs; rw [m]
  rw [Complex.ofReal_div,map_div₀,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ nz]
  unfold size
  push_cast
  simp only [map_add,map_mul,map_natCast,s]
  linear_combination -2 * (heavy r : ℂ) * d

/-- The weight and difference are read from the rational character rows.
A positive integral contribution precludes a negative Galois sign. -/
theorem conjugate_row (σ : ℂ ≃+* ℂ) (s : σ (heavyDim : ℂ) = 6 - heavyDim)
    (r t : Row) (p : 0 < light r) (ε : ℂ) (sign : ε = 1 ∨ ε = -1)
    (dim : σ ((size r / mass : ℝ) : ℂ) = ε * ((size t / mass : ℝ) : ℂ))
    (a : σ (left r : ℂ) = ε * left t) (b : σ (right r : ℂ) = ε * right t) :
    light t = light r ∧ heavy t + heavy r = 2 * light r ∧
    weight t = weight r ∧ difference t = difference r := by
  have nz : (mass : ℂ) ≠ 0 := by exact_mod_cast (show mass ≠ 0 by unfold mass; linarith [heavyDim_gt])
  have eq := conjugate_size σ s r
  rw [dim,Complex.ofReal_div,mul_assoc,div_mul_cancel₀ _ nz] at eq
  unfold size at eq
  push_cast at eq
  have pos : ε = 1 := by
    rcases sign with sign|sign
    · exact sign
    rw [sign] at eq
    have e := coordinates (a := -(light t : ℤ)) (b := -(heavy t : ℤ))
      (c := light r) (d := 2 * (light r : ℤ) - heavy r) (by push_cast; linear_combination eq)
    omega
  rw [pos,one_mul] at eq a b
  have e := coordinates (a := light t) (b := heavy t)
    (c := light r) (d := 2 * (light r : ℤ) - heavy r) (by push_cast; exact eq)
  unfold left at a
  unfold right at b
  push_cast at a b
  simp only [map_div₀,map_ofNat,map_add,map_sub,map_intCast] at a b
  refine ⟨by omega,by omega,?_,?_⟩
  · have h : (weight t : ℂ) = weight r := by linear_combination -2 * a - 2 * b
    exact_mod_cast h
  · have h : (difference t : ℂ) = difference r := by linear_combination -2 * a + 2 * b
    exact_mod_cast h

end CatLib.RankFive.Izumi
