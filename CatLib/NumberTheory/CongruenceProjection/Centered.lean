/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:51:42 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Constant
public import CatLib.NumberTheory.CongruenceProjection.Diagonal

/-! # The trace inequality after removing an invariant vector

Palcoux, *Grothendieck rings of rank 5*, Lemma 5.3 (5.5), pp. 8–9.
Unnormalized sums of basis vectors are permitted, and the rank is arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))
local notation "S" => inversion R

private theorem centered_coefficient (g : V ≃ₗᵢ[ℂ] V) (v w : V)
    {k n : ℝ} (hn : 0 < n) (nw : ‖w‖^2 = n) (dot : (inner ℂ w v).re = k)
    (fix : g w = w) :
    let x := v - (↑(k/n):ℂ) • w
    (inner ℂ x (g x)).re = (inner ℂ v (g v)).re - k * (k/n) := by
  have h := g.inner_map_map w v
  rw [fix] at h
  have dot' : (inner ℂ v w).re = k := by rw [← inner_conj_symm, Complex.conj_re, dot]
  have wn : (inner ℂ w w).re = n := (inner_self_eq_norm_sq (𝕜 := ℂ) w).trans nw
  dsimp only
  simp only [map_sub, map_smul, fix, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, h, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dot, dot', wn]
  field_simp
  ring

variable {ρ} {v w : V}

/-- An invariant vector of squared norm `n` and overlap `k` with the test
vector gives the shift `k/n` in the trace inequality. -/
theorem UpperType.centered_bound (hv : UpperType ρ 1 2 v)
    (sw : ρ S w = w) (tw : ρ (upper 2) w = w)
    {k n t Q : ℝ} (hk : 0 < k) (hn : 0 < n) (nv : ‖v‖^2 = k) (nw : ‖w‖^2 = n)
    (dot : (inner ℂ w v).re = k)
    (sv : (inner ℂ v (ρ S v)).re = k*t)
    (rv : (inner ℂ v (ρ S (ρ (upper 2) (ρ S v)))).re = k*Q) :
    Q ≤ 1 ∧ 2*|t-k/n| + 2*(k/n) - 1 ≤ Q := by
  let g := ρ S * ρ (upper 2) * ρ S
  have gw : g w = w := by simp only [g, LinearIsometryEquiv.coe_mul, Function.comp_apply, sw, tw]
  change (inner ℂ v (g v)).re = k*Q at rv
  constructor
  · have h := re_inner_isometry_le g v
    rw [rv, nv] at h
    exact (mul_le_mul_iff_right₀ hk).mp (by simpa only [mul_one] using h)
  let x := v - (↑(k/n):ℂ) • w
  have hx : UpperType ρ 1 2 x := hv.sub ((trivial_type_of_fixed ρ w sw tw).smul _)
  have id := centered_coefficient (1 : V ≃ₗᵢ[ℂ] V) v w hn nw dot rfl
  change (inner ℂ x x).re = (inner ℂ v v).re - k*(k/n) at id
  have nx : ‖x‖^2 = k - k*(k/n) := by
    simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq, nv] using id
  have bound := hx.constant_bound
  change 2 * |(inner ℂ x (ρ S x)).re| ≤ ‖x‖^2 + (inner ℂ x (g x)).re at bound
  rw [centered_coefficient _ _ _ hn nw dot sw, centered_coefficient _ _ _ hn nw dot gw,
    sv, rv, nx, ← mul_sub, abs_mul, abs_of_pos hk] at bound
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [bound]

end CatLib.CongruenceProjection
