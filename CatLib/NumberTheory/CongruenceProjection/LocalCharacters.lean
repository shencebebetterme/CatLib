/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:39:51 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Product

/-! # Local factors and conductors of a Dirichlet character

For coprime levels the conductor is the product of the two local conductors.
The primitive value at two used by Palcoux, *Grothendieck rings of rank 5*,
Lemma 5.2, is read off from the odd component at unramified conductor.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open DirichletCharacter
variable {A B : ℕ} (co : A.Coprime B) (χ : DirichletCharacter ℂ (A*B))
local notation "e" => ZMod.chineseRemainder co

/-- Restriction to the first local group of units. -/
def leftFactor : DirichletCharacter ℂ A :=
  MulChar.ofUnitHom (χ.toUnitHom.comp
    ((prodUnits e).symm.toMonoidHom.comp (.inl _ _)))

/-- Restriction to the second local group of units. -/
def rightFactor : DirichletCharacter ℂ B :=
  MulChar.ofUnitHom (χ.toUnitHom.comp
    ((prodUnits e).symm.toMonoidHom.comp (.inr _ _)))

theorem leftFactor_apply (u : (ZMod A)ˣ) :
    leftFactor co χ u = χ ((prodUnits e).symm (u,1)) := by
  simp only [leftFactor, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MonoidHom.inl_apply, MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom]

theorem rightFactor_apply (u : (ZMod B)ˣ) :
    rightFactor co χ u = χ ((prodUnits e).symm (1,u)) := by
  simp only [rightFactor, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom]

theorem leftFactor_inv : leftFactor co χ⁻¹ = (leftFactor co χ)⁻¹ := by
  apply MulChar.ext
  intro u
  rw [leftFactor_apply, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', leftFactor_apply]

theorem rightFactor_inv : rightFactor co χ⁻¹ = (rightFactor co χ)⁻¹ := by
  apply MulChar.ext
  intro u
  rw [rightFactor_apply, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', rightFactor_apply]

private theorem units_projection (u : (ZMod (A*B))ˣ) :
    (ZMod.unitsMap (dvd_mul_right A B) u, ZMod.unitsMap (dvd_mul_left B A) u) =
      prodUnits e u := by
  apply Prod.ext
  · apply Units.ext
    exact congrArg (fun f : ZMod (A*B) →+* ZMod A => f u)
      (RingHom.ext_zmod (ZMod.castHom (dvd_mul_right A B) (ZMod A))
        ((RingHom.fst _ _).comp (e).toRingHom))
  · apply Units.ext
    exact congrArg (fun f : ZMod (A*B) →+* ZMod B => f u)
      (RingHom.ext_zmod (ZMod.castHom (dvd_mul_left B A) (ZMod B))
        ((RingHom.snd _ _).comp (e).toRingHom))

theorem factorization :
    changeLevel (dvd_mul_right A B) (leftFactor co χ) *
    changeLevel (dvd_mul_left B A) (rightFactor co χ) = χ := by
  apply MulChar.ext
  intro u
  simp only [MulChar.mul_apply, changeLevel_def, MulChar.ofUnitHom_coe,
    MonoidHom.comp_apply, MulChar.coe_toUnitHom, leftFactor_apply, rightFactor_apply]
  rw [← map_mul, ← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
    units_projection co, MulEquiv.symm_apply_apply]

private theorem conductor_prod {M : ℕ} (f g : DirichletCharacter ℂ M)
    (h : f.conductor.Coprime g.conductor) :
    (f*g).conductor = f.conductor * g.conductor := by
  refine Nat.dvd_antisymm ((f.conductor_mul_dvd_lcm_conductor g).trans (Nat.lcm_dvd_mul ..))
    (h.mul_dvd_of_dvd_of_dvd ?_ ?_)
  · have hf := (conductor_mul_dvd_lcm_conductor (f*g) g⁻¹).trans (Nat.lcm_dvd_mul ..)
    rw [mul_inv_cancel_right, conductor_inv] at hf
    exact h.dvd_of_dvd_mul_right hf
  · have hg := (conductor_mul_dvd_lcm_conductor (g*f) f⁻¹).trans (Nat.lcm_dvd_mul ..)
    rw [mul_inv_cancel_right, conductor_inv, mul_comm g f] at hg
    exact h.symm.dvd_of_dvd_mul_right hg

variable [NeZero A] [NeZero B]

theorem conductor_factorization :
    χ.conductor = (leftFactor co χ).conductor * (rightFactor co χ).conductor := by
  have h : (leftFactor co χ).conductor.Coprime (rightFactor co χ).conductor :=
    co.of_dvd (conductor_dvd_level _) (conductor_dvd_level _)
  conv_lhs => rw [← factorization co χ]
  rw [conductor_prod] <;> simp only [conductor_changeLevel]
  exact h

theorem primitive_two_of_left_trivial (odd : Odd B) (triv : leftFactor co χ = 1) :
    χ.primitiveCharacter 2 = rightFactor co χ 2 := by
  have h := factorization co χ
  rw [triv, map_one, one_mul] at h
  have unit : IsCoprime (2 : ℤ) (B:ℤ) := by
    simpa using Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr odd)
  have z := primitiveCharacter_changeLevel_apply (dvd_mul_left B A) (rightFactor co χ) 2
  rw [h, primitiveCharacter_apply_of_isCoprime _ unit] at z
  simpa only [Int.cast_ofNat] using z

end CatLib.CongruenceProjection
