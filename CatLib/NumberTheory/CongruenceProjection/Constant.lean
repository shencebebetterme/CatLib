/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:49:48 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Compression
public import CatLib.NumberTheory.CongruenceProjection.OddLower
public import CatLib.NumberTheory.CongruenceProjection.BinaryLevel

/-! # The constant-character inequality

On the subspace fixed by the diagonals and the even upper unipotents, the
real part of the second rotation bounds the inversion coefficient from below
(Palcoux, *Grothendieck rings of rank 5*, Lemma 5.3, pp. 8–9). On the
lower-level-two projection the two-primary inversion is an involution. We
apply the odd-factor inequality to its two eigenspaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem UpperType.add {N : ℕ} {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)}
    {χ : DirichletCharacter ℂ N} {k : ℕ} {v w : V}
    (hv : UpperType ρ χ k v) (hw : UpperType ρ χ k w) : UpperType ρ χ k (v + w) where
  fixed := by rw [map_add, hv.fixed, hw.fixed]
  eigen u := by rw [map_add, hv.eigen, hw.eigen, smul_add]

private theorem involution_bound (g h : V ≃ₗᵢ[ℂ] V) (v : V)
    (sqg : g (g v) = v) (comm : h (g v) = g (h v))
    (hp : -‖v + g v‖^2 ≤ 3 * (inner ℂ (v + g v) (h (v + g v))).re)
    (hm : -‖v - g v‖^2 ≤ 3 * (inner ℂ (v - g v) (h (v - g v))).re) :
    2 * |(inner ℂ v (g (h v))).re| ≤ ‖v‖^2 + (inner ℂ v (h v)).re := by
  have cross : inner ℂ (g v) (h v) = inner ℂ v (g (h v)) := by
    have eq := g.inner_map_map (g v) (h v)
    rw [sqg] at eq
    exact eq.symm
  have hp' := re_inner_isometry_le h (v + g v)
  have hm' := re_inner_isometry_le h (v - g v)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    cross, comm, g.inner_map_map, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    g.norm_map, RCLike.re_to_complex, Complex.add_re, Complex.sub_re] at hp hm hp' hm'
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hp, hm'], by linarith only [hm, hp']⟩

section Split
variable {A B : ℕ} [NeZero A] [NeZero B] (co : A.Coprime B)
  {ρ : SL(2,ZMod (A*B)) →* (V ≃ₗᵢ[ℂ] V)} {v : V}
local notation "L" => leftAction co ρ
local notation "H" => rightAction co ρ
local notation "S" => inversion (ZMod (A*B))
local notation "S₁" => inversion (ZMod A)
local notation "S₂" => inversion (ZMod B)

omit [NeZero B] in
theorem local_projection_commute (y : SL(2,ZMod B)) (d : ℕ) (v : V) :
    H y (lowerProjection L d v) = lowerProjection L d (H y v) := by
  simp only [lowerProjection, map_smul, map_sum, ← local_commute]

omit [NeZero B] in
private theorem type_projection (hv : UpperType H 1 1 v) (d : ℕ) :
    UpperType H 1 1 (lowerProjection L d v) where
  fixed := by rw [local_projection_commute, hv.fixed]
  eigen u := by rw [local_projection_commute, hv.eigen, MulChar.one_apply_coe, one_smul, one_smul]

omit [NeZero A] in
private theorem local_second (odd : Odd B)
    (hl : UpperType L 1 2 v) (hr : UpperType H 1 1 v) :
    inner ℂ v (ρ S (ρ (upper 2) (ρ S v))) =
      inner ℂ v (L (lower (-2)) (H S₂ v)) := by
  have hu : (1 : DirichletCharacter ℂ B) 2 = 1 := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using MulChar.one_apply_coe (R' := ℂ)
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd))
  have eq := local_unit_word co hr hr odd (S₁ * upper 2 * S₁)
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hu, one_mul] at eq
  rw [local_twist_word co, eq, (right_translate co hl S₂).trivial_word]

include co in
private theorem split_constant (odd : Odd B) (nil : IsNilpotent (2 : ZMod A))
    (hv : UpperType ρ 1 2 v) :
    2 * |(inner ℂ v (ρ S v)).re| ≤ ‖v‖^2 + (inner ℂ v (ρ S (ρ (upper 2) (ρ S v)))).re := by
  have hl : UpperType L 1 2 v := by
    have one : leftFactor co 1 = 1 := by
      apply MulChar.ext
      intro u
      rw [leftFactor_apply, MulChar.one_apply_coe, MulChar.one_apply_coe]
    simpa only [one] using hv.left co
  have hr : UpperType H 1 1 v := by
    have one : rightFactor co 1 = 1 := by
      apply MulChar.ext
      intro u
      rw [rightFactor_apply, MulChar.one_apply_coe, MulChar.one_apply_coe]
    exact (show UpperType H 1 2 v from by simpa only [one] using hv.right co).odd_upper odd
  have hd : (1 : DirichletCharacter ℂ A).conductor ∣ 2 := by
    rw [DirichletCharacter.conductor_one]; exact one_dvd _
  have hn : IsNilpotent (↑(2:ℕ) : ZMod A) := by simpa
  let z := lowerProjection L 2 v
  let r := v - z
  have hz : UpperType H 1 1 z := type_projection co hr 2
  have hy := left_translate co hz S₁
  have inv := involution_bound (L S₁) (H S₂) z (hl.project hd hn).trivial_inversion
    (local_commute co ρ S₁ S₂ z).symm
    ((hz.add hy).odd_inversion_lower odd) ((hz.sub hy).odd_inversion_lower odd)
  have hs : inner ℂ v (ρ S v) = inner ℂ z (L S₁ (H S₂ z)) := by
    have h := (right_translate co hl S₂).inversion_project hl (dvd_refl 2) hd hn
    rw [← local_projection_commute] at h
    rw [local_inversion co]
    exact h.symm
  have hq : inner ℂ v (ρ S (ρ (upper 2) (ρ S v))) = inner ℂ z (H S₂ z) +
      inner ℂ r (L (lower (-2)) (H S₂ r)) := by
    rw [local_second co odd hl hr, lower_two_split, ← local_projection_commute, ← map_sub]
  have low : -‖r‖^2 ≤ (inner ℂ r (L (lower (-2)) (H S₂ r))).re :=
    neg_norm_sq_le_re_inner_isometry (L (lower (-2)) * H S₂) r
  have py : ‖z‖^2 + ‖r‖^2 = ‖v‖^2 := lowerProjection_pythagoras L 2 v
  rw [hs, hq, Complex.add_re]
  linarith only [inv, low, py]
end Split

variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N


variable {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)} {v : V}

/-- Lower bound for the second rotation on every vector fixed by the
diagonal torus and the even upper-unipotent subgroup. -/
theorem UpperType.constant_bound (hv : UpperType ρ 1 2 v) :
    2 * |(inner ℂ v (ρ (inversion R) v)).re| ≤ ‖v‖^2 +
      (inner ℂ v (ρ (inversion R) (ρ (upper 2) (ρ (inversion R) v)))).re := by
  obtain ⟨a, b, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have : NeZero b := ⟨by have := Nat.odd_iff.mp odd; omega⟩
  have nil : IsNilpotent (2 : ZMod (2^a)) := by
    simpa only [Nat.cast_ofNat] using even_nilpotent (a := a) (dvd_refl 2)
  exact split_constant ((Nat.coprime_two_left.mpr odd).pow_left a) odd nil hv

end CatLib.CongruenceProjection
