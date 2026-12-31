/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:22:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Restriction

/-! # The prime-field power-series case suffices

This formulation of the arithmetic theorem is a proposition. The reduction
from complete local curves is independent of the theorem itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} {k : Type} [Field k] [Finite k]

/-- The three-punctured line case of de Jong's finite-image statement,
in the integral formulation with prime-field power-series coefficients.
No bound on the dimension and no residual irreducibility are required. -/
def ThreePointFinite (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p],
    ∀ (D : Type) [Fintype D] [DecidableEq D]
      (L : MRep (Rational.absolute k) D (PowerSeries (ZMod ℓ))),
      Adic L → Unramified k L → GeometricFinite k L

theorem ThreePointFinite.line [Fact ℓ.Prime] (h : ThreePointFinite ℓ p) : LineFiniteness ℓ p := by
  intro k _ _ _ R _ _ _ _ _ _ _ c D _ _ L t s
  cases finite_or_infinite R with
  | inl => exact (Set.finite_univ (α := Matrix D D R)).subset (subset_univ _)
  | inr i =>
    let := ZMod.algebra R ℓ
    obtain ⟨_,_,_,d,u⟩ := c.parameterize (ZMod ℓ) i
    let v := Module.finBasis (PowerSeries (ZMod ℓ)) R
    have a : Unramified k (overSeries v L) := by
      intro g y
      exact (congrArg (baseMatrix D v) (s _ y)).trans (map_one _)
    have m := h k _ (overSeries v L) (t.restrictScalars v u) a
    apply Set.Finite.of_finite_image (f := baseMatrix D v) _ (restrict_injective v).injOn
    rw [← range_comp]
    exact m

open PowerSeries

omit [Finite k] in
theorem series_curve : Curve (PowerSeries k) := by
  intro b h
  refine ⟨b.order.toNat,?_⟩
  rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton,← (isUnit_divided_by_X_pow_order h).dvd_mul_right,
    X_pow_order_mul_divXPowOrder]

theorem series_residue : Finite (ResidueField (PowerSeries k)) := by
  apply Finite.of_surjective (fun z : k => residue (PowerSeries k) (C z))
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  refine ⟨constantCoeff x,Ideal.Quotient.eq.mpr ?_⟩
  rw [← ker_coeff_eq_max_ideal,RingHom.mem_ker,map_sub,constantCoeff_C,sub_self]

theorem line_iff [Fact ℓ.Prime] : ThreePointFinite ℓ p ↔ LineFiniteness ℓ p := by
  refine ⟨ThreePointFinite.line,fun h => ?_⟩
  have := CharP.of_ringHom_of_ne_zero (C : ZMod ℓ →+* PowerSeries (ZMod ℓ)) ℓ
    (Fact.out : ℓ.Prime).ne_zero
  have := series_residue (k := ZMod ℓ)
  have : IsAdicComplete (maximalIdeal (PowerSeries (ZMod ℓ))) (PowerSeries (ZMod ℓ)) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  intro A _ _ _ D _ _ L t s
  exact h A _ series_curve D L t s

end CatLib.Frobenius.Deformation
