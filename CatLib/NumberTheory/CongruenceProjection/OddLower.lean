/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:48:31 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Unramified

/-! # The lower bound for the odd factor at trivial type

On a level prime to two, the four vectors with representatives `1`, `S`,
`U(1)S`, `U(2)S` have the same real cross term. Positivity proves the
lower bound `-1/3` needed for Lemma 5.3 in Palcoux, *Grothendieck rings
of rank 5*, pp. 8–9.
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

variable {ρ} {v : V}

theorem UpperType.odd_upper (hv : UpperType ρ 1 2 v) (odd : Odd N) : UpperType ρ 1 1 v where
  fixed := by
    let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)
    have hu : (u:R) = (↑(2:ℕ):R) := ZMod.coe_unitOfCoprime ..
    simpa only [← hu, u.mul_inv, Nat.cast_one] using hv.upper_multiple (↑u⁻¹:R)
  eigen := hv.eigen

theorem re_inner_isometry_le (g : V ≃ₗᵢ[ℂ] V) (v : V) :
    (inner ℂ v (g v)).re ≤ ‖v‖^2 := by
  refine Complex.re_le_norm _ |>.trans ((norm_inner_le_norm ..).trans_eq ?_)
  rw [g.norm_map, sq]

theorem neg_norm_sq_le_re_inner_isometry (g : V ≃ₗᵢ[ℂ] V) (v : V) :
    -‖v‖^2 ≤ (inner ℂ v (g v)).re := by
  have h : |(inner ℂ v (g v)).re| ≤ ‖v‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans_eq ?_)
    rw [g.norm_map, sq]
  exact (abs_le.mp h).1

theorem UpperType.odd_inversion_lower (hv : UpperType ρ 1 1 v) (odd : Odd N) :
    -‖v‖^2 ≤ 3 * (inner ℂ v (ρ S v)).re := by
  let z := ρ S v
  let y := ρ (upper 1) z
  let t := ρ (upper 2) z
  have cross (u : Rˣ) : inner ℂ z (ρ (upper (u:R)) z) = inner ℂ v z := by
    have h := (ρ S).inner_map_map z (ρ (upper (u:R)) z)
    rw [show ρ S z = v from hv.trivial_inversion] at h
    have eq := hv.unit_twist_word hv u
    rw [MulChar.one_apply_coe, one_mul] at eq
    exact h.symm.trans eq
  have vz : inner ℂ v y = inner ℂ v z := hv.upper_shift 1 z
  have vt : inner ℂ v t = inner ℂ v z := hv.upper_shift 2 z
  have zy : inner ℂ z y = inner ℂ v z := cross 1
  have zt : inner ℂ z t = inner ℂ v z := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      cross (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd))
  have yt : inner ℂ y t = inner ℂ v z := by
    have step : ρ (upper 1) y = t := by
      have h := congrArg (fun g : SL(2,R) => ρ g z) (upper_mul (1:R) 1)
      simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, one_add_one_eq_two]
        using h
    rw [← step]
    exact ((ρ (upper 1)).inner_map_map z y).trans zy
  have nz : ‖z‖ = ‖v‖ := LinearIsometryEquiv.norm_map ..
  have ny : ‖y‖ = ‖v‖ := ((ρ (upper 1)).norm_map z).trans nz
  have nt : ‖t‖ = ‖v‖ := ((ρ (upper 2)).norm_map z).trans nz
  have pos := sq_nonneg (‖v + z + y + t‖)
  simp only [norm_add_sq (𝕜 := ℂ), inner_add_left, yt, zt, zy, vt, vz,
    map_add, nz, ny, nt, RCLike.re_to_complex] at pos
  change -‖v‖^2 ≤ 3 * (inner ℂ v z).re
  linarith only [pos]

end CatLib.CongruenceProjection
