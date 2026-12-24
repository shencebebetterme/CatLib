/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:54:46 +08:00
-/
module

public import CatLib.FusionRing.Analysis.BasisRays

/-! # Fusion bialgebras before normalization

Liu, Palcoux and Wu, Definition 2.13. We use function coordinates for
the commutative algebra. Multiplicativity of modular conjugation implies
the permutation description, even before normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- General Fourier data with a distinguished atom of arbitrary mass
and an arbitrary positive coefficient on the inverse image of the unit. -/
structure FourierPair (I A : Type*) [Fintype I] [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] where
  fourier : (I → ℂ) ≃ₗ[ℂ] A
  integral : (I → ℂ) →ₗ[ℂ] ℂ
  trace : A →ₗ[ℂ] ℂ
  integral_positive : IsPositiveTrace integral
  trace_positive : IsPositiveTrace trace
  plancherel : ∀ f g, trace (star (fourier f) * fourier g) = integral (star f * g)
  schur : ∀ f g, 0 ≤ f → 0 ≤ g → 0 ≤ fourier.symm (fourier f * fourier g)
  modular : ∀ f g, fourier.symm (star (fourier (f * g))) =
    fourier.symm (star (fourier f)) * fourier.symm (star (fourier g))
  unit : I
  scale : ℝ
  scale_pos : 0 < scale
  jones : fourier.symm 1 = (scale : ℂ) • point unit

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

def FusionBialgebra.toFourierPair (P : FusionBialgebra I A) : FourierPair I A where
  fourier := P.fourier
  integral := P.integral
  trace := P.trace
  integral_positive := P.integral_positive
  trace_positive := P.trace_positive
  plancherel := P.plancherel
  schur := P.schur
  modular f g := by
    funext i
    rw [P.conjugation,Pi.mul_apply,Pi.mul_apply,P.conjugation,P.conjugation,star_mul']
  unit := P.unit
  scale := 1
  scale_pos := one_pos
  jones := by rw [Complex.ofReal_one,one_smul,P.point_unit]

namespace FourierPair
variable (P : FourierPair I A)

/-- Modular conjugation. -/
def conj (f : I → ℂ) := P.fourier.symm (star (P.fourier f))

theorem conj_conj (f : I → ℂ) : P.conj (P.conj f) = f := by
  simp only [conj,LinearEquiv.apply_symm_apply,star_star,LinearEquiv.symm_apply_apply]

theorem conj_mul (f g : I → ℂ) : P.conj (f*g) = P.conj f * P.conj g := P.modular f g

theorem conj_smul (r : ℂ) (f : I → ℂ) : P.conj (r • f) = star r • P.conj f := by
  rw [conj,conj,map_smul,star_smul,map_smul]

theorem exists_partner (i : I) : ∃ j, P.conj (point i) j ≠ 0 := by
  by_contra! h
  have hz : P.conj (point i) = 0 := funext h
  apply point_ne_zero i
  rw [← P.conj_conj (point i),hz]
  simp [conj]

def partner (i : I) := (P.exists_partner i).choose

theorem partner_eval (f : I → ℂ) (i : I) : P.conj f (P.partner i) = star (f i) := by
  apply mul_right_cancel₀ (show P.conj (point i) (P.partner i) ≠ 0 from
    (P.exists_partner i).choose_spec)
  have e := P.conj_mul f (point i)
  rw [point_mul,P.conj_smul] at e
  exact congrFun e.symm _

theorem conjugation (f : I → ℂ) (i : I) : P.conj f i = star (f (P.partner i)) := by
  have e := P.partner_eval (P.conj f) i
  rw [P.conj_conj] at e
  rw [e,star_star]

theorem partner_involutive : Function.Involutive P.partner := by
  intro i
  have e := P.conjugation (point i) (P.partner i)
  rw [P.partner_eval,point_self,star_injective.eq_iff,point_apply] at e
  split at e
  · assumption
  · exact False.elim (one_ne_zero e)

def dual : Equiv.Perm I := P.partner_involutive.toPerm

theorem point_mass (i : I) : 0 < P.integral (point i) := by
  obtain ⟨r,p,h⟩ := P.integral_positive.2.2 _ (point_ne_zero i)
  rw [point_star,point_mul,point_self,one_smul] at h
  exact h.symm ▸ Complex.zero_lt_real.mpr p

/-- The dimension of the pair, measured relative to the unit mass. -/
def dimension : ℂ := P.integral 1 / P.integral (point P.unit)

theorem scale_ne : (P.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.scale_pos.ne'

theorem unit_trace :
    P.trace 1 = (P.scale : ℂ)^2 * P.integral (point P.unit) := by
  have e := P.plancherel (P.fourier.symm 1) (P.fourier.symm 1)
  rw [LinearEquiv.apply_symm_apply,star_one,one_mul,P.jones,star_smul,
    Complex.star_def,Complex.conj_ofReal,point_star,smul_mul_assoc,mul_smul_comm,
    point_mul,point_self,one_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← pow_two] at e
  exact e

end FourierPair
end CatLib
