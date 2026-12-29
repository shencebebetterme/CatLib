/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:37:27 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.JointNorm

/-! # The unramified two-primary factor

In the trivial diagonal type the two upper cosets at two give two orthogonal
components, with compressed inversion eigenvalues `1` and `-1/2`. On the
complement of lower level two only the second coefficient survives. This
gives the odd-conductor maximum in Palcoux, *Grothendieck rings of rank 5*,
Lemma 5.2, p. 8 without an irreducible decomposition.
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

private theorem orthogonal_weighted (x y : V) (orth : inner ℂ x y = 0) (l m : ℂ) :
    ‖l • x + m • y‖ ≤ max ‖l‖ ‖m‖ * ‖x+y‖ := by
  have h : inner ℂ (l • x) (m • y) = 0 := by simp [inner_smul_left, inner_smul_right, orth]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_add_sq (𝕜 := ℂ), h, map_zero, mul_zero, add_zero,
    mul_pow, norm_add_sq (𝕜 := ℂ), orth, map_zero, mul_zero, add_zero,
    norm_smul, norm_smul, mul_pow, mul_pow, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) 2) (sq_nonneg _))

variable {ρ} {v w : V} {k : ℕ}

omit [NeZero N] in
theorem UpperType.trivial_inversion (hv : UpperType ρ 1 k v) : ρ S (ρ S v) = v := by
  rw [hv.inversion_sq, MulChar.one_apply (isUnit_one.neg), one_smul]

omit [NeZero N] in
theorem UpperType.trivial_word (hv : UpperType ρ 1 k v) (t : R) :
    ρ S (ρ (upper t) (ρ S v)) = ρ (lower (-t)) v := by
  rw [hv.twist_word, MulChar.one_apply (isUnit_one.neg), one_smul]

theorem UpperType.upper_shift (hw : UpperType ρ 1 1 w) (t : R) (x : V) :
    inner ℂ w (ρ (upper t) x) = inner ℂ w x := by
  have h := (ρ (upper t)).inner_map_map w x
  rw [hw.upper_fixed] at h
  exact h

/-- Compression to the upper fixed space at trivial diagonal character.
Only the two parameters differing by the unit one are needed. -/
theorem UpperType.trivial_inversion_bound (hv : UpperType ρ 1 1 v)
    (hw : UpperType ρ 1 1 w) (l m : ℂ) :
    ‖l * inner ℂ w (ρ S v) + m * inner ℂ w v‖ ≤
      max ‖l+m‖ ‖-l/2+m‖ * (‖w‖ * ‖v‖) := by
  let z := ρ S v
  let y := ρ (upper 1) z
  let A := v + (z+y)
  let B := (v+v) - (z+y)
  have vz : inner ℂ z v = inner ℂ v z := by
    have h := (ρ S).inner_map_map v z
    rw [show ρ S z = v from hv.trivial_inversion] at h
    exact h
  have vy : inner ℂ v y = inner ℂ v z := hv.upper_shift 1 z
  have yv : inner ℂ y v = inner ℂ v z := by rw [← inner_conj_symm, vy, inner_conj_symm, vz]
  have zy : inner ℂ z y = inner ℂ v z := by
    have h := (ρ S).inner_map_map z y
    rw [show ρ S z = v from hv.trivial_inversion] at h
    have e := hv.unit_twist_word hv 1
    rw [Units.val_one, map_one, one_mul] at e
    exact h.symm.trans e
  have yz : inner ℂ y z = inner ℂ v z := by rw [← inner_conj_symm, zy, inner_conj_symm, vz]
  have zz : inner ℂ z z = inner ℂ v v := (ρ S).inner_map_map ..
  have yy : inner ℂ y y = inner ℂ v v := ((ρ (upper 1)).inner_map_map z z).trans zz
  have orth : inner ℂ A B = 0 := by
    simp only [A, B, inner_add_left, inner_sub_right, inner_add_right, yy, zz, yz, zy, yv, vy, vz]
    ring
  have eq : A+B = (3:ℂ) • v := by unfold A B; module
  have h := (norm_inner_le_norm (𝕜 := ℂ) w ((l+m) • A + (-l/2+m) • B)).trans
    (mul_le_mul_of_nonneg_left (orthogonal_weighted A B orth (l+m) (-l/2+m)) (norm_nonneg _))
  have e : inner ℂ w ((l+m) • A + (-l/2+m) • B) =
      3 * (l * inner ℂ w (ρ S v) + m * inner ℂ w v) := by
    have wy : inner ℂ w y = inner ℂ w z := hw.upper_shift 1 z
    change _ = 3 * (l * inner ℂ w z + m * inner ℂ w v)
    simp only [A, B, inner_add_right, inner_smul_right, inner_sub_right, wy]
    ring
  rw [e, norm_mul, eq, norm_smul] at h
  norm_num at h
  linarith only [h]

/-- Orthogonal splitting of the second coefficient at lower level two. -/
theorem lower_two_split (w v : V) (ρ : SL(2,R) →* (V ≃ₗᵢ[ℂ] V)) :
    inner ℂ w (ρ (lower (-2:R)) v) =
      inner ℂ (lowerProjection ρ 2 w) (lowerProjection ρ 2 v) +
      inner ℂ (w - lowerProjection ρ 2 w) (ρ (lower (-2:R)) (v - lowerProjection ρ 2 v)) := by
  have fix (x : V) : ρ (lower (-2:R)) (lowerProjection ρ 2 x) = lowerProjection ρ 2 x := by
    simpa using lowerProjection_fixed ρ 2 x (-1)
  have e := (ρ (lower (-2:R))).inner_map_map (lowerProjection ρ 2 w) v
  rw [fix] at e
  rw [map_sub, fix, inner_sub_right, inner_sub_left, inner_sub_left, e,
    ← lowerProjection_inner_of_fixed ρ 2 w _ (lowerProjection_fixed ρ 2 v),
    inner_lowerProjection_of_fixed ρ 2 _ v (lowerProjection_fixed ρ 2 w)]
  ring

/-- Joint local estimate at trivial diagonal type. It suffices that two
be nilpotent at the local level, which includes level one. -/
theorem UpperType.unramified_joint_bound (hv : UpperType ρ 1 1 v) (hw : UpperType ρ 1 1 w)
    (nil : IsNilpotent (2:R)) (l m : ℂ) :
    ‖l * inner ℂ w (ρ S v) + m * inner ℂ w (ρ S (ρ (upper 2) (ρ S v)))‖ ≤
      max (max ‖l+m‖ ‖-l/2+m‖) ‖m‖ * (‖w‖ * ‖v‖) := by
  have hd : (1 : DirichletCharacter ℂ N).conductor ∣ 2 := by
    rw [DirichletCharacter.conductor_one]; exact one_dvd _
  have hn : IsNilpotent (↑(2:ℕ):R) := by simpa
  rw [hv.trivial_word, lower_two_split, mul_add, ← add_assoc,
    ← hv.inversion_project hw (one_dvd _) hd hn, ← one_mul (‖_ + _‖)]
  apply split_norm_le ρ 2 w v zero_le_one (by positivity)
  · rw [one_mul]
    exact ((hv.project hd hn).trivial_inversion_bound (hw.project hd hn) l m).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · rw [one_mul, norm_mul]
    exact mul_le_mul (le_max_right ..)
      ((norm_inner_le_norm ..).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
      (norm_nonneg _) (by positivity)

end CatLib.CongruenceProjection
