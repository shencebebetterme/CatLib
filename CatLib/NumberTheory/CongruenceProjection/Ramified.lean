/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:35:55 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.OrthogonalOrbit
public import CatLib.NumberTheory.CongruenceProjection.JointNorm

/-! # The two-primary bound at ramified conductor

The lower coefficient vanishes on level `c` in either variable. Its estimate
on the orthogonal complement and the inversion estimate on level `c` give
the maximum in Palcoux, *Grothendieck rings of rank 5*, Lemma 5.2 (p. 8).
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {a : ℕ}
local notation "N" => (2^a : ℕ)
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ρ : SL(2,ZMod (2^a)) →* (V ≃ₗᵢ[ℂ] V)} {v w : V}
local notation "S" => inversion R

variable {χ ψ : DirichletCharacter ℂ (2^a)}
set_option backward.isDefEq.respectTransparency false

/-- The second coefficient is supported on the orthogonal complement
of the lower-unipotent invariants of conductor level. -/
theorem UpperType.lower_two_residual (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    {r : ℕ} (hc : χ.conductor = 4*r) (eq : ψ.conductor = χ.conductor) :
    inner ℂ (w - lowerProjection ρ χ.conductor w)
      (ρ (lower (-2:R)) (v - lowerProjection ρ χ.conductor v)) =
      inner ℂ w (ρ (lower (-2:R)) v) := by
  obtain ⟨u, x, move, hu⟩ := binary_move χ hc
  have nil : IsNilpotent (χ.conductor:R) :=
    even_nilpotent (by rw [hc]; omega)
  have hp := hv.project (dvd_refl χ.conductor) nil
  have hq := hw.project (dvd_of_eq eq) nil
  have hu' : (u:R) = 1 + (-2)*(-(r*x)) := by rw [hu]; ring
  have fix (z : V) : ρ (lower ((-2:R)*((u:R)-1))) (lowerProjection ρ χ.conductor z) =
      lowerProjection ρ χ.conductor z := by
    rw [show (-2:R)*((u:R)-1) = χ.conductor * (-x) by rw [hu, hc]; push_cast; ring]
    exact lowerProjection_fixed ρ _ _ _
  rw [map_sub, inner_sub_right,
    hp.lower_zero (hw.sub hq) _ _ u hu' move (Or.inl (fix v)), sub_zero,
    inner_sub_left, hv.lower_zero hq _ _ u hu' move (Or.inr (fix w)), sub_zero]

theorem UpperType.ramified_second_bound (hv : UpperType ρ χ 1 v)
    (hw : UpperType ρ ψ 1 w) {b : ℕ} (hc : χ.conductor = 4 * 2^b) :
    Real.sqrt χ.conductor * ‖inner ℂ w (ρ (lower (-2:R)) v)‖ ≤ 2 * (‖w‖ * ‖v‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hc, Nat.cast_mul, Nat.cast_ofNat,
    mul_pow, mul_pow, mul_assoc]
  have h := mul_le_mul_of_nonneg_left (hv.lower_two_bound hw hc) (by norm_num : (0:ℝ) ≤ 4)
  norm_num at h ⊢
  exact h

/-- Joint two-primary estimate for every nontrivial local character. -/
theorem UpperType.ramified_joint_bound (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    (ne : χ ≠ 1) (eq : ψ.conductor = χ.conductor) (l m : ℂ) :
    Real.sqrt χ.conductor * ‖l * inner ℂ w (ρ S v) +
      m * inner ℂ w (ρ S (ρ (upper 2) (ρ S v)))‖ ≤
      max ‖l‖ (2*‖m‖) * (‖w‖ * ‖v‖) := by
  obtain ⟨b, hc⟩ := binary_conductor χ ne
  have nil : IsNilpotent (χ.conductor:R) :=
    even_nilpotent (by rw [hc]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have hp := hv.project (dvd_refl χ.conductor) nil
  have hq := hw.project (dvd_of_eq eq) nil
  apply split_norm_le ρ χ.conductor w v (Real.sqrt_nonneg _) (by positivity)
  · rw [← hv.inversion_project hw (one_dvd _) (dvd_refl _) nil,
      norm_mul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hp.inversion_bound hq) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hn : ‖χ (-1)‖ = 1 := by
      simpa only [Units.val_neg, Units.val_one] using χ.unit_norm_eq_one (-1)
    rw [hv.twist_word, inner_smul_right, norm_mul, norm_mul, hn, one_mul,
      ← hv.lower_two_residual hw hc eq, mul_left_comm]
    have h := mul_le_mul_of_nonneg_left
      ((hv.sub hp).ramified_second_bound (hw.sub hq) hc) (norm_nonneg m)
    rw [← mul_assoc ‖m‖ (2:ℝ), mul_comm ‖m‖ (2:ℝ)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end CatLib.CongruenceProjection
