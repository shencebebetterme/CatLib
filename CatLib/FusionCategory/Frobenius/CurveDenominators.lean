/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:12:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PolynomialDenominators
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Testing denominators at geometric points of a principal open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k : Type} [Field k] [Finite J] {a b D : MvPolynomial J k}
local notation "R₀" => MvPolynomial J k
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀
local notation "F₀" => AlgebraicClosure k

/-- The only information needed from the local ring of the curve
is that division there respects vanishing at the marked point. -/
def Centered {L W : Type} [Field L] [CommRing W]
    (x : J → AlgebraicClosure k) (z : R₀ →+* L) (i : W →+* L) : Prop :=
  ∀ a b u, z a = z b * i u → MvPolynomial.aeval x b = 0 → MvPolynomial.aeval x a = 0

theorem pole (nz : b ≠ 0)
    (test : ∀ x : J → F₀, MvPolynomial.aeval x D ≠ 0 →
      ∃ (L W : Type) (_ : Field L) (_ : CommRing W) (z : R₀ →+* L) (i : W →+* L),
        Centered x z i ∧ z b ≠ 0 ∧ ∃ u, z a = z b * i u) :
    ∃ m : ℕ, b ∣ D^m * a := by
  obtain ⟨A,B,t,c,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b nz
  have rad : D * A ∈ (Ideal.span {B}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := F₀),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [map_mul]
    by_cases h : MvPolynomial.aeval x D = 0
    · rw [h,zero_mul]
    obtain ⟨L,W,_,_,z,i,hc,nb,u,e⟩ := test x h
    rw [map_mul,ne_eq,mul_eq_zero,not_or] at nb
    rw [map_mul,map_mul,mul_assoc] at e
    rw [hc A B u (mul_left_cancel₀ nb.1 e)
      ((MvPolynomial.mem_zeroLocus_iff.mp hx) B (Ideal.mem_span_singleton_self B)),mul_zero]
  obtain ⟨m,hm⟩ := rad
  rw [Ideal.mem_span_singleton,mul_pow] at hm
  have mB := c.symm.pow_right.dvd_of_dvd_mul_right hm
  refine ⟨m,?_⟩
  rw [mul_left_comm]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left mB _)

open MulAction

def LocalBound (D b : R₀) (s : LiftRing R₀) : Prop :=
  ∀ x : J → F₀, MvPolynomial.aeval x D ≠ 0 →
    ∃ (L W : Type) (_ : Field L) (_ : CommRing W) (y : S₀ →+* L) (i : W →+* L),
      Centered x (y.comp inc) i ∧ y (inc b) ≠ 0 ∧
        ∀ g : Deck R₀, ∃ u, y (g • s) = y (inc b) * i u

theorem LocalBound.clears [IsIntegrallyClosed (MvPolynomial J k)]
    {s : S₀} (h : LocalBound D b s) (nz : b ≠ 0) : Clears inc D b s := by
  let O := orbit (Deck R₀) s
  let := (finite_orbit s).fintype
  apply product_clears nz
  intro j
  obtain ⟨r,hr⟩ := deck_invariant _ (fun g => product_fixed b g j (s := s))
  have test (x : J → F₀) (hx : MvPolynomial.aeval x D ≠ 0) :
      ∃ (L W : Type) (_ : Field L) (_ : CommRing W) (z : R₀ →+* L) (i : W →+* L),
        Centered x z i ∧ z (b ^ Nat.card O) ≠ 0 ∧ ∃ u, z r = z (b ^ Nat.card O) * i u := by
    obtain ⟨L,W,_,_,y,i,ct,ne,m⟩ := h x hx
    refine ⟨L,W,inferInstance,inferInstance,y.comp inc,i,ct,?_,?_⟩
    · rw [map_pow]
      exact pow_ne_zero _ ne
    have u (a : O) : ∃ w, y a.val = y (inc b) * i w := by
      obtain ⟨g,eg⟩ := mem_orbit_iff.mp a.property
      rw [← eg]
      exact m g
    choose w hw using u
    rw [map_pow,RingHom.comp_apply,hr]
    exact product_mul O _ y i w hw j
  obtain ⟨m,u,hu⟩ := pole (pow_ne_zero _ nz) test
  refine ⟨m,u,?_⟩
  rw [← hr,← map_pow,← map_mul,← map_mul,hu]

end CatLib.Frobenius.External.Companion.Affine.Jets
