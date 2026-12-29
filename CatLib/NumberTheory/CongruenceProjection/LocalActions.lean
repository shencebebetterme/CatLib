/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:40:43 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Support
public import CatLib.NumberTheory.CongruenceProjection.LocalCharacters

/-! # Two commuting local congruence actions

Restrictions through the Chinese remainder isomorphism commute, and
upper-unipotent invariants of prescribed diagonal type restrict to the local
types. This implements the local step of Palcoux, *Grothendieck rings of rank 5*,
§5.2 (p. 8) inside the original Hilbert space.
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

/-- Restrict to the first congruence factor. -/
def leftAction : SL(2,ZMod A) →* (V ≃ₗᵢ[ℂ] V) :=
  ρ.comp ((prodSL e).symm.toMonoidHom.comp (.inl _ _))

/-- Restrict to the second congruence factor. -/
def rightAction : SL(2,ZMod B) →* (V ≃ₗᵢ[ℂ] V) :=
  ρ.comp ((prodSL e).symm.toMonoidHom.comp (.inr _ _))

local notation "L" => leftAction co ρ
local notation "H" => rightAction co ρ

theorem local_commute (x : SL(2,ZMod A)) (y : SL(2,ZMod B)) (v : V) :
    L x (H y v) = H y (L x v) := by
  have h : L x * H y = H y * L x := by
    simp only [leftAction, rightAction, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul,
      Prod.mk_mul_mk, one_mul, mul_one]
  exact congrArg (fun g : V ≃ₗᵢ[ℂ] V => g v) h

theorem local_action (z : SL(2,R)) (v : V) :
    ρ z v = L (prodSL e z).1 (H (prodSL e z).2 v) := by
  have h : ρ z = L (prodSL e z).1 * H (prodSL e z).2 := by
    simp only [leftAction, rightAction, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk,
      one_mul, mul_one, Prod.mk.eta, MulEquiv.symm_apply_apply]
  exact congrArg (fun g : V ≃ₗᵢ[ℂ] V => g v) h

theorem local_inversion (v : V) : ρ S v = L S₁ (H S₂ v) := by
  rw [local_action co, prodSL_inversion]

theorem local_twist_word (v : V) :
    ρ S (ρ (upper 2) (ρ S v)) =
      L S₁ (L (upper 2) (L S₁ (H S₂ (H (upper 2) (H S₂ v)))) ) := by
  have h := local_action co ρ (S * upper 2 * S) v
  simpa only [map_mul, prodSL_inversion, prodSL_upper, map_ofNat, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_ofNat, Prod.snd_ofNat, LinearIsometryEquiv.coe_mul,
    Function.comp_apply] using h

variable [NeZero A] [NeZero B] {ρ} {χ : DirichletCharacter ℂ (A*B)} {k : ℕ} {v : V}

theorem UpperType.left (hv : UpperType ρ χ k v) : UpperType L (leftFactor co χ) k v where
  fixed := by
    have h := hv.upper_multiple ((e).symm (1,0))
    rw [local_action co, prodSL_upper, map_mul, map_natCast, RingEquiv.apply_symm_apply,
      Prod.mk_mul_mk, mul_one, mul_zero, upper_zero, map_one] at h
    exact h
  eigen u := by
    have h := hv.eigen ((prodUnits e).symm (u,1))
    rw [local_action co, prodSL_diagonal, MulEquiv.apply_symm_apply, diagonal_one, map_one] at h
    rw [leftFactor_apply]
    exact h

theorem UpperType.right (hv : UpperType ρ χ k v) : UpperType H (rightFactor co χ) k v where
  fixed := by
    have h := hv.upper_multiple ((e).symm (0,1))
    rw [local_action co, prodSL_upper, map_mul, map_natCast, RingEquiv.apply_symm_apply,
      Prod.mk_mul_mk, mul_zero, mul_one, upper_zero, map_one] at h
    exact h
  eigen u := by
    have h := hv.eigen ((prodUnits e).symm (1,u))
    rw [local_action co, prodSL_diagonal, MulEquiv.apply_symm_apply, diagonal_one, map_one] at h
    rw [rightFactor_apply]
    exact h

end CatLib.CongruenceProjection
