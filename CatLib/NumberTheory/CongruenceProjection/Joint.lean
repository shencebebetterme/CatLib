/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:42:27 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Compression
public import CatLib.NumberTheory.CongruenceProjection.Ramified
public import CatLib.NumberTheory.CongruenceProjection.Unramified

/-! # A joint conductor estimate for inversion and the second rotation

This proves the unitary congruence estimate of Palcoux, *Grothendieck rings
of rank 5*, Lemma 5.2 (p. 8), for vectors of arbitrary norm and all nonzero
levels. Factoring the two actions on the same space permits compression on
the odd factor before applying the two-primary estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Numerator of the joint bound, with the primitive character value at two. -/
def jointNumerator (c : ℕ) (ξ l m : ℂ) : ℝ :=
  if Odd c then max (max ‖l + ξ*m‖ ‖-l/2 + ξ*m‖) ‖m‖ else max ‖l‖ (2*‖m‖)

theorem jointNumerator_nonneg (c : ℕ) (ξ l m : ℂ) : 0 ≤ jointNumerator c ξ l m := by
  unfold jointNumerator
  split <;> positivity

section Binary
variable {a B : ℕ} [NeZero B] (co : (2^a).Coprime B)
  (χ : DirichletCharacter ℂ (2^a*B))
local notation "F" => leftFactor co χ
local notation "G" => rightFactor co χ

private theorem odd_iff_trivial (odd : Odd B) : Odd χ.conductor ↔ leftFactor co χ = 1 := by
  rw [conductor_factorization co χ, Nat.odd_mul, and_iff_left (odd.of_dvd_nat (G).conductor_dvd_level)]
  constructor
  · intro h
    by_contra ne
    obtain ⟨b, hb⟩ := binary_conductor F ne
    rw [hb, Nat.odd_iff] at h
    omega
  · intro h
    rw [h, DirichletCharacter.conductor_one]
    exact odd_one

private theorem local_bound (odd : Odd B) {ρ : SL(2,ZMod (2^a)) →* (V ≃ₗᵢ[ℂ] V)}
    {v w : V} (hv : UpperType ρ F 1 v) (hw : UpperType ρ (leftFactor co χ⁻¹) 1 w) (l m : ℂ) :
    Real.sqrt (F).conductor * ‖l * inner ℂ w (ρ (inversion (ZMod (2^a))) v) +
      (G 2 * m) * inner ℂ w
        (ρ (inversion (ZMod (2^a))) (ρ (upper 2) (ρ (inversion (ZMod (2^a))) v)))‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m * (‖w‖ * ‖v‖) := by
  have unit : ‖G 2‖ = 1 := by
    simpa using (G).unit_norm_eq_one (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd))
  have eq : ‖G 2 * m‖ = ‖m‖ := by rw [norm_mul, unit, one_mul]
  rw [leftFactor_inv] at hw
  unfold jointNumerator
  split
  next ho =>
    have ht := (odd_iff_trivial co χ odd).mp ho
    rw [ht, inv_one] at hw
    rw [ht] at hv
    have nil : IsNilpotent (2 : ZMod (2^a)) := by
      simpa only [Nat.cast_ofNat] using even_nilpotent (a := a) (dvd_refl 2)
    rw [ht, DirichletCharacter.conductor_one, Nat.cast_one, Real.sqrt_one, one_mul,
      primitive_two_of_left_trivial co χ odd ht, ← eq]
    exact hv.unramified_joint_bound hw nil l (G 2 * m)
  next he =>
    have ne := (odd_iff_trivial co χ odd).not.mp he
    rw [← eq]
    exact hv.ramified_joint_bound hw ne (DirichletCharacter.conductor_inv _) l (G 2 * m)

include co in
private theorem joint_bound_binary (odd : Odd B)
    {ρ : SL(2,ZMod (2^a*B)) →* (V ≃ₗᵢ[ℂ] V)}
    {v w : V} (hv : UpperType ρ χ 1 v) (hw : UpperType ρ χ⁻¹ 1 w) (l m : ℂ) :
    let s := ρ (inversion (ZMod (2^a*B)))
    Real.sqrt χ.conductor * ‖l * inner ℂ w (s v) + m * inner ℂ w (s (ρ (upper 2) (s v)))‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m * (‖w‖ * ‖v‖) := by
  dsimp only
  rw [hw.compressed_inversion co, hv.compressed_second co hw odd, ← mul_assoc m, mul_comm m,
    show Real.sqrt χ.conductor = Real.sqrt (F).conductor * Real.sqrt (G).conductor by
      rw [conductor_factorization co χ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]]
  have h := local_bound co χ odd (hv.left_compressed co) (hw.left co) l m
  let K := jointNumerator χ.conductor (χ.primitiveCharacter 2) l m
  have hn : 0 ≤ K := jointNumerator_nonneg ..
  have hv' := hv.right_compression_norm co
  calc
    _ ≤ Real.sqrt (G).conductor * (K * (‖w‖ * ‖rightCompression co ρ v‖)) := by
      rw [mul_comm (Real.sqrt (F).conductor), mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = K * (‖w‖ * (Real.sqrt (G).conductor * ‖rightCompression co ρ v‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' (norm_nonneg _)) hn
end Binary

/-- The joint bound between the upper fixed spaces of inverse diagonal types. -/
theorem UpperType.joint_bound {N : ℕ} [NeZero N]
    {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)} {χ : DirichletCharacter ℂ N}
    {v w : V} (hv : UpperType ρ χ 1 v) (hw : UpperType ρ χ⁻¹ 1 w) (l m : ℂ) :
    Real.sqrt χ.conductor *
      ‖l * inner ℂ w (ρ (inversion (ZMod N)) v) +
       m * inner ℂ w (ρ (inversion (ZMod N)) (ρ (upper 2) (ρ (inversion (ZMod N)) v)))‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m * (‖w‖ * ‖v‖) := by
  obtain ⟨a, b, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have : NeZero b := ⟨by have := Nat.odd_iff.mp odd; omega⟩
  exact joint_bound_binary ((Nat.coprime_two_left.mpr odd).pow_left a) χ odd hv hw l m

end CatLib.CongruenceProjection
