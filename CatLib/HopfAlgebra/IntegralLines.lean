/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:24:07 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodePeriod
public import CatLib.HopfAlgebra.QuasiRep.CoincidentIntegrals
public import Canon.RingTheory.Frobenius.Trace
public import Mathlib.RingTheory.SimpleModule.Basic
import Canon.RingTheory.HopfAlgebra.LarsonSweedler.Proofs

/-! # Integral lines, Maschke's criterion and Radford's character

Use the Hopf-module argument of R588–591 for the submodules already
used by CatLib for quasi-Hopf algebras. This also identifies the
character in Radford's formula with the action on that integral line.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Module Coalgebra HopfAlgebra
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "ε" => Bialgebra.counitAlgHom k H

namespace IntegralPairing

theorem left_line :
    finrank k (leftIntegrals ε) = 1 ∧
      ∃ t ∈ leftIntegrals ε, t ≠ 0 ∧ ∀ u ∈ leftIntegrals ε, ∃ c : k, u = c • t :=
  (HopfAlgebra.finrank_leftIntegrals_eq_one_proved k H).1

theorem right_line :
    finrank k (rightIntegrals ε) = 1 ∧
      ∃ t ∈ rightIntegrals ε, t ≠ 0 ∧ ∀ u ∈ rightIntegrals ε, ∃ c : k, u = c • t :=
  (HopfAlgebra.finrank_leftIntegrals_eq_one_proved k H).2

theorem finrank_rightIntegrals : finrank k (rightIntegrals ε) = 1 :=
  (right_line k H).1

/-- An invariant Frobenius equivalence of the regular module and a
linear functional whose kernel contains no nonzero left ideal. -/
theorem exists_frobenius :
    (∃ e : H ≃ₗ[k] Dual k H, ∀ a x y : H, e (a * x) y = e x (y * a)) ∧
      ∃ θ : H →ₗ[k] k, θ.IsFrobeniusTrace :=
  HopfAlgebra.exists_linearEquiv_dual_and_isFrobeniusTrace_proved k H

theorem semisimple_iff_integral :
    IsSemisimpleRing H ↔ ∃ t ∈ leftIntegrals ε, ε t ≠ 0 :=
  (HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved k H).1

theorem semisimple_iff_integral_sq :
    IsSemisimpleRing H ↔ ∀ t ∈ leftIntegrals ε, t ≠ 0 → t * t ≠ 0 :=
  (HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved k H).2.2.1

theorem semisimple_iff_integral_idempotent :
    IsSemisimpleRing H ↔
      ∀ t ∈ leftIntegrals ε, t ≠ 0 → ∃ c : k, c ≠ 0 ∧ IsIdempotentElem (c • t) :=
  (HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved k H).2.2.2.1

/-- Maschke's criterion with a unique normalized witness. -/
theorem semisimple_iff_unique_normalized :
    IsSemisimpleRing H ↔ ∃! t : H, t ∈ leftIntegrals ε ∧ ε t = 1 := by
  rw [semisimple_iff_integral k H]
  constructor
  · rintro ⟨t, ht, hε⟩
    let u := (ε t)⁻¹ • t
    have hu : u ∈ leftIntegrals ε := (leftIntegrals ε).smul_mem _ ht
    have h1 : ε u = 1 := by rw [show u = (ε t)⁻¹ • t from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hε]
    refine ⟨u, ⟨hu, h1⟩, fun v hv => ?_⟩
    have h0 : u ≠ 0 := fun e => zero_ne_one ((map_zero ε).symm.trans (e ▸ h1))
    obtain ⟨c, rfl⟩ :=
      (HopfAlgebra.isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved k H).2.2.2.2
        u hu v hv.1 h0
    have hc := hv.2
    rw [map_smul, h1, smul_eq_mul, mul_one] at hc
    rw [hc, one_smul]
  · rintro ⟨t, ⟨ht, h⟩, _⟩
    exact ⟨t, ht, h.trans_ne one_ne_zero⟩

end IntegralPairing

namespace HopfModulus
open IntegralPairing
variable {k H} (m : HopfModulus k H)

omit [FiniteDimensional k H] in
theorem character_eq (h : finrank k (leftIntegrals ε) = 1) :
    m.character = integralCharacter ε h := by
  obtain ⟨t, ht, hI, hχ⟩ := m.character_spec
  exact ((integralCharacter_eq_iff ε h hI ht m.character).mpr hχ).symm

theorem coincident_iff :
    HasCoincidentIntegrals ε ↔ m.character = ε := by
  rw [m.character_eq (left_line k H).1]
  exact hasCoincidentIntegrals_iff ε (left_line k H).1 (right_line k H).1

theorem character_eq_counit [IsSemisimpleRing H] : m.character = ε := by
  obtain ⟨t, ht, h⟩ := (semisimple_iff_integral k H).mp inferInstance
  exact (m.character_eq (left_line k H).1).trans
    (integralCharacter_eq_of_counit_ne_zero ε (left_line k H).1 ht h)

end HopfModulus
end CatLib
