/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:48 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclicKernel
public import CatLib.GroupTheory.IndicatorPowers
public import CatLib.GroupTheory.Cocycle3

/-! # Detecting cyclic associator classes by a power indicator

Multiplication of the pentagon around an orbit bounds the order of the
indicator. At a generator the indicator is a complete invariant of a
normalized cocycle up to gauge, for any abelian group of coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib
open GroupIndicator

section Period

variable {G A : Type*} [Group G] [CommGroup A]

theorem GroupIndicator.factor_nat (ω : G → G → G → A) (x : G) (m : ℕ) :
    factor ω x m = ∏ i ∈ Finset.range m, ω x (x^i) x := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [Nat.cast_succ, factor_succ, h, zpow_natCast, Finset.prod_range_succ]

end Period

theorem AssociatorCohomologous.factor_eq {G A : Type*} [CommGroup G] [CommGroup A]
    {ω η : G → G → G → A} (h : AssociatorCohomologous ω η)
    (g : G) {m : ℕ} (hm : g ^ m = 1) : factor ω g m = factor η g m := by
  rw [factor_nat, factor_nat, h.period_eq g hm]

namespace IsAssociatorCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A] {ω η : G → G → G → A}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
include h n

/-- The period at a degree is a root of unity of order dividing its order. -/
theorem factor_pow_order (g : G) : factor ω g (orderOf g) ^ orderOf g = 1 := by
  rw [factor_nat, ← h.period_pow n, pow_orderOf_eq_one]
  simp [n.left]

/-- Two normalized associators on a finite cyclic group are cohomologous
if and only if their periods agree on the chosen generator. -/
theorem cohomologous_iff_factor (h' : IsAssociatorCocycle η) (n' : IsNormalizedAssociator η)
    (g : G) (gen : ∀ a, ∃ m : ℕ, g ^ m = a) :
    AssociatorCohomologous ω η ↔ factor ω g (orderOf g) = factor η g (orderOf g) := by
  refine ⟨fun e => e.factor_eq g (pow_orderOf_eq_one g), fun e => ?_⟩
  have hc := h.mul h'.inv
  have norm : IsNormalizedAssociator (ω * η⁻¹) :=
    hc.normalized_of_middle (by simp [n.middle,n'.middle])
  have period : ∏ i ∈ Finset.range (orderOf g), (ω * η⁻¹) g (g^i) g = 1 := by
    rw [← factor_nat, factor_mul, factor_inv, e, mul_inv_cancel]
  obtain ⟨j,hj⟩ := hc.exists_cochain_of_period norm g gen period
  refine ⟨j, fun a b c => ?_⟩
  rw [← hj]
  simp [mul_left_comm]

end IsAssociatorCocycle
end CatLib
