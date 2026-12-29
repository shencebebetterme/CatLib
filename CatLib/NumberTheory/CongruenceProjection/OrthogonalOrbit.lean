/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:17 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.BinaryLevel
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # An orthogonal orbit for the ramified squared twist

This proves the ramified estimate in Palcoux, *Grothendieck rings of rank 5*,
§5.2, p. 8 using Bessel's inequality. Project to lower level `2c`, where `c`
is the local conductor. There, `c/4` lower translates are pairwise orthogonal
and give equal absolute matrix coefficients against every upper-fixed vector.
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

/-- Bessel's inequality in the normalization for equal-length vectors. -/
theorem sum_inner_sq_le {I : Type*} [Fintype I] (z : I → V) (w v : V)
    (hn : ∀ i, ‖z i‖ = ‖v‖) (orth : Pairwise fun i j => inner ℂ (z i) (z j) = 0) :
    ∑ i, ‖inner ℂ w (z i)‖^2 ≤ ‖w‖^2 * ‖v‖^2 := by
  by_cases hv : v = 0
  · have zero (i : I) : z i = 0 := norm_eq_zero.mp (by rw [hn, hv, norm_zero])
    simp [zero, hv]
  let t : I → V := fun i => (‖v‖:ℂ)⁻¹ • z i
  have ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have on : Orthonormal ℂ t := by
    constructor
    · intro i
      simp [t, norm_smul, hn, ne]
    · intro i j h
      simp only [t, inner_smul_left, inner_smul_right, orth h, mul_zero]
  have eq (i : I) : ‖inner ℂ (t i) w‖^2 = ‖inner ℂ w (z i)‖^2 / ‖v‖^2 := by
    rw [← inner_conj_symm, Complex.norm_conj]
    simp [t, inner_smul_right, mul_pow, div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0 < ‖v‖^2)).mp
  simpa only [eq, Finset.sum_div] using on.sum_inner_products_le (s := Finset.univ) w

set_option backward.isDefEq.respectTransparency false

variable {χ ψ : DirichletCharacter ℂ (2^a)}

/-- Projecting the source at twice the conductor leaves the coefficient
of `L(-2)` unchanged. -/
theorem UpperType.lower_two_project (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    {r : ℕ} (hr : χ.conductor = 4*r) :
    inner ℂ w (ρ (lower (-2:R)) (lowerProjection ρ (8*r) v)) =
      inner ℂ w (ρ (lower (-2:R)) v) := by
  have eq (t : R) :
      inner ℂ w (ρ (lower (-2:R)) (ρ (lower ((↑(8*r):R)*t)) v)) =
        inner ℂ w (ρ (lower (-2:R)) v) := by
    let u := (odd_unit (-(2*(r:R)*t))).unit
    have hu : (u:R) = 1 + 2*(-(2*(r:R)*t)) := (odd_unit _).unit_spec
    have hc : χ u = 1 := character_one χ (dvd_refl χ.conductor) u (-t) (by
      rw [hu, hr]; push_cast; ring)
    have h := hv.lower_change hw (-2) (2*r*t) u (by rw [hu]; ring)
    rw [hc, one_mul, show (-2:R) * (u:R) = -2 + ↑(8*r)*t by rw [hu]; push_cast; ring,
      lower_add, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] at h
    exact h
  simp only [lowerProjection, map_smul, map_sum, inner_smul_right, inner_sum, eq]
  simp [ZMod.card, nsmul_eq_mul]

/-- The lower translates with the indicated odd parameters are pairwise
orthogonal at level `2c`. -/
theorem UpperType.lower_two_orthogonal (hv : UpperType ρ χ 1 v)
    {b : ℕ} (hc : χ.conductor = 4 * 2^b)
    (fixed : ∀ t : R, ρ (lower ((↑(8*2^b:ℕ):R)*t)) v = v) :
    Pairwise fun i j : Fin (2^b) =>
      inner ℂ (ρ (lower (-2*(1 + 2*(i.val:R)))) v)
        (ρ (lower (-2*(1 + 2*(j.val:R)))) v) = 0 := by
  obtain ⟨u, x, move, hu⟩ := binary_move χ hc
  let p := fun i : Fin (2^b) => (-2:R)*(1 + 2*(i.val:R))
  have h {i j : Fin (2^b)} (lt : i < j) :
      inner ℂ (ρ (lower (p i)) v) (ρ (lower (p j)) v) = 0 := by
    obtain ⟨z, hz⟩ := binary_difference (a := a) lt
    let t := -4 * ((j.val:R) - i.val)
    have he : p j = p i + t := by unfold p t; ring
    rw [he, lower_add, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.inner_map_map]
    apply hv.lower_zero hv t (-(z*x)) u _ move
    · left
      rw [show t * ((u:R)-1) = ↑(8*2^b:ℕ) * (-((j.val:R)-i.val)*x) by
        unfold t; rw [hu]; push_cast; ring]
      exact fixed _
    · rw [hu, hz]; unfold t; ring
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact h lt
  rw [← inner_conj_symm, h gt, map_zero]

/-- At a nontrivial two-primary conductor the absolute second coefficient
is bounded by `2/√c` times the product of the two norms. -/
theorem UpperType.lower_two_bound (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    {b : ℕ} (hc : χ.conductor = 4 * 2^b) :
    (↑(2^b : ℕ) : ℝ) * ‖inner ℂ w (ρ (lower (-2:R)) v)‖^2 ≤ ‖w‖^2 * ‖v‖^2 := by
  let P := lowerProjection ρ (8 * 2^b) v
  have hp : UpperType ρ χ 1 P := hv.project
    (by rw [hc]; exact mul_dvd_mul_right (by decide : 4 ∣ 8) _)
    (even_nilpotent (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _))
  let z := fun i : Fin (2^b) => ρ (lower (-2 * (1 + 2*(i.val:R)))) P
  have hn (i : Fin (2^b)) : ‖z i‖ = ‖P‖ := LinearIsometryEquiv.norm_map ..
  have h := sum_inner_sq_le z w P hn
    (hp.lower_two_orthogonal hc (lowerProjection_fixed ρ (8 * 2^b) v))
  have coeff (i : Fin (2^b)) : ‖inner ℂ w (z i)‖ = ‖inner ℂ w (ρ (lower (-2:R)) v)‖ := by
    let u := (odd_unit (i.val:R)).unit
    have hu : (u:R) = 1 + 2*(i.val:R) := (odd_unit _).unit_spec
    have eq := hp.lower_change hw (-2) (-(i.val:R)) u (by rw [hu]; ring)
    change ‖inner ℂ w (ρ (lower (-2 * (1 + 2*(i.val:R)))) P)‖ = _
    rw [← hu, eq, norm_mul, χ.unit_norm_eq_one, one_mul, hv.lower_two_project hw hc]
  simp only [coeff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (lowerProjection_norm_le ρ (8*2^b) v) _) (sq_nonneg _))

end CatLib.CongruenceProjection
