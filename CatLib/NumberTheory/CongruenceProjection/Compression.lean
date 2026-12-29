/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:41:19 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.LocalActions
public import CatLib.NumberTheory.CongruenceProjection.JointNorm

/-! # Compression on the odd local factor

After splitting the level, one lower-rank estimate controls the odd
factor for both words. Their ratio is the local character evaluated at
two (Palcoux, *Grothendieck rings of rank 5*, §5.2, p. 8).
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {A B : ℕ} (co : A.Coprime B)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : SL(2,ZMod (A*B)) →* (V ≃ₗᵢ[ℂ] V))
local notation "e" => ZMod.chineseRemainder co
local notation "R" => ZMod (A*B)
local notation "S" => inversion R
local notation "S₁" => inversion (ZMod A)
local notation "S₂" => inversion (ZMod B)

local notation "L" => leftAction co ρ
local notation "H" => rightAction co ρ
variable [NeZero A] [NeZero B]

/-- Invert on the second factor, then project to upper invariants there. -/
def rightCompression (v : V) : V := unipotentProjection H 1 (H S₂ v)

omit [NeZero A] in
theorem left_compression (x : SL(2,ZMod A)) (v : V) :
    L x (rightCompression co ρ v) = rightCompression co ρ (L x v) := by
  simp only [rightCompression, unipotentProjection, map_smul, map_sum, local_commute]

variable {ρ} {χ ψ : DirichletCharacter ℂ (A*B)} {v w : V}

theorem UpperType.left_compressed (hv : UpperType ρ χ 1 v) :
    UpperType L (leftFactor co χ) 1 (rightCompression co ρ v) where
  fixed := by rw [left_compression, (hv.left co).fixed]
  eigen u := by
    rw [left_compression, (hv.left co).eigen]
    simp only [rightCompression, unipotentProjection, map_smul, ← Finset.smul_sum]
    rw [smul_comm]

omit [NeZero A] [NeZero B] in
theorem left_translate {ξ : DirichletCharacter ℂ B} {k : ℕ} (hv : UpperType H ξ k v)
    (x : SL(2,ZMod A)) : UpperType H ξ k (L x v) where
  fixed := by rw [← local_commute, hv.fixed]
  eigen u := by rw [← local_commute, hv.eigen, map_smul]

omit [NeZero A] [NeZero B] in
theorem right_translate {ξ : DirichletCharacter ℂ A} {k : ℕ} (hv : UpperType L ξ k v)
    (x : SL(2,ZMod B)) : UpperType L ξ k (H x v) where
  fixed := by rw [local_commute, hv.fixed]
  eigen u := by rw [local_commute, hv.eigen, map_smul]

omit [NeZero A] in
theorem local_unit_word {ξ θ : DirichletCharacter ℂ B} (hv : UpperType H ξ 1 v)
    (hw : UpperType H θ 1 w) (odd : Odd B) (x : SL(2,ZMod A)) :
    inner ℂ w (L x (H S₂ (H (upper 2) (H S₂ v)))) = ξ 2 * inner ℂ w (L x (H S₂ v)) := by
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)
  have hu : (u : ZMod B) = 2 := by simp [u]
  have eq := (left_translate co hv x).unit_twist_word hw u
  rw [hu] at eq
  rw [local_commute, local_commute, local_commute]
  exact eq

theorem UpperType.right_compression_norm (hv : UpperType ρ χ 1 v) :
    Real.sqrt (rightFactor co χ).conductor * ‖rightCompression co ρ v‖ ≤ ‖v‖ := by
  let ξ := rightFactor co χ
  have h := projected_norm_sq_le_mul H ξ 1 v (hv.right co).fixed (hv.right co).eigen
  rw [one_pow, Nat.gcd_one_right, Nat.cast_one, ← mul_div_assoc, mul_one] at h
  have pos : 0 < (ξ.conductor:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ξ.conductor_ne_zero
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt pos.le, mul_comm]
  exact (le_div_iff₀ pos).mp h

theorem UpperType.compressed_inversion (hw : UpperType ρ ψ 1 w) (v : V) :
    inner ℂ w (ρ S v) = inner ℂ w (L S₁ (rightCompression co ρ v)) := by
  rw [local_inversion co, local_commute, left_compression, rightCompression,
    inner_unipotentProjection_of_fixed H 1 _ _ (hw.right co).fixed]

theorem UpperType.compressed_second (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    (odd : Odd B) :
    inner ℂ w (ρ S (ρ (upper 2) (ρ S v))) =
      rightFactor co χ 2 *
        inner ℂ w (L S₁ (L (upper 2) (L S₁ (rightCompression co ρ v)))) := by
  let x := S₁ * upper 2 * S₁
  have h := local_unit_word co (hv.right co) (hw.right co) odd x
  rw [local_commute co ρ x S₂ v, ← inner_unipotentProjection_of_fixed H 1 _ (H S₂ (L x v))
    (hw.right co).fixed] at h
  change _ = _ * inner ℂ w (rightCompression co ρ (L x v)) at h
  rw [← left_compression] at h
  rw [local_twist_word co]
  simpa only [x, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using h

end CatLib.CongruenceProjection
