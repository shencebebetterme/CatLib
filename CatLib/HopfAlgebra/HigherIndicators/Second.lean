/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:38:54 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Definition
public import CatLib.HopfAlgebra.IntegralLines
public import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
public import Canon.Hopf.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Proofs.Indicator

/-! # Second indicators of simple modules

The two choices of normalized integral agree by uniqueness. Transport
R624–626 along this equality and express invariance as adjointness of
the module action and the action through the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Module

section
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

theorem integral_eq_normalizedIntegral : integral k H = Hopf.normalizedIntegral k H :=
  ((IntegralPairing.semisimple_iff_unique_normalized k H).mp inferInstance).unique
    ⟨integral_mem k H, integral_norm k H⟩
    ⟨Hopf.isLeftIntegral_normalizedIntegral k H, Hopf.counit_normalizedIntegral k H⟩

variable {H} {V : Type*} [AddCommGroup V] [Module k V]

theorem indicator_eq (π : H →ₐ[k] End k V) (m : ℕ) :
    indicator k π m = Hopf.frobeniusSchurIndicator m π := by
  rw [indicator, integral_eq_normalizedIntegral]
  rfl
end

section
variable (k H V : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
local notation "ρ" => (Algebra.lsmul k k V : H →ₐ[k] End k V)

theorem irreducible_lsmul [IsSimpleModule H V] : Hopf.IsIrreducibleRep ρ := by
  refine ⟨IsSimpleModule.nontrivial H V, fun W hW => ?_⟩
  let U : Submodule H V := { W.toAddSubmonoid with smul_mem' := hW }
  rcases eq_bot_or_eq_top U with h | h
  · left
    exact congrArg (Submodule.restrictScalars k) h
  · right
    exact congrArg (Submodule.restrictScalars k) h

/-- Moving the action across the pairing applies the antipode. -/
def Invariant (β : LinearMap.BilinForm k V) : Prop :=
  ∀ (a : H) (v w : V), β (a • v) w = β v (antipode k a • w)

theorem intertwines_dual_iff (β : LinearMap.BilinForm k V) :
    Hopf.IsRepHom ρ (Hopf.dualRep ρ) β ↔ Invariant k H V β := by
  constructor
  · exact fun h a v w => DFunLike.congr_fun (DFunLike.congr_fun (h a) v) w
  · exact fun h a => LinearMap.ext fun v => LinearMap.ext fun w => h a v w

theorem invariant_iff (β : LinearMap.BilinForm k V) :
    Hopf.IsInvariantForm ρ β ↔ Invariant k H V β :=
  Hopf.isRepHom_dualRep_iff_invariant.symm.trans (intertwines_dual_iff k H V β)
end

variable (H V : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] [AddCommGroup V] [Module ℂ V] [Module H V]
    [IsScalarTower ℂ H V] [IsSimpleModule H V]
local notation "ρ" => (Algebra.lsmul ℂ ℂ V : H →ₐ[ℂ] End ℂ V)
local notation "ν" => indicator ℂ ρ 2

/-- A vanishing second indicator detects failure of self-duality. -/
theorem two_eq_zero_iff :
    ν = 0 ↔ ¬ ∃ e : V ≃ₗ[ℂ] Dual ℂ V, Invariant ℂ H V e.toLinearMap := by
  rw [indicator_eq, (Hopf.frobeniusSchurIndicator_two_eq_zero_iff_proved ρ
    (irreducible_lsmul ℂ H V)).2]
  simp only [intertwines_dual_iff]

/-- Indicator one detects symmetric self-duality. -/
theorem two_eq_one_iff :
    ν = 1 ↔ ∃ b : LinearMap.BilinForm ℂ V,
      b.Nondegenerate ∧ (∀ v w, b v w = b w v) ∧ Invariant ℂ H V b := by
  rw [indicator_eq, (Hopf.frobeniusSchurIndicator_two_eq_one_iff_proved ρ
    (irreducible_lsmul ℂ H V)).2]
  simp only [invariant_iff]

/-- The remaining possibility is a nondegenerate skew pairing. -/
theorem two_trichotomy_and_neg_one :
    (ν = 0 ∨ ν = 1 ∨ ν = -1) ∧
      (ν = -1 ↔ ∃ b : LinearMap.BilinForm ℂ V, b ≠ 0 ∧ Invariant ℂ H V b ∧
        b.Nondegenerate ∧ ∀ v w, b w v = -b v w) := by
  have h := irreducible_lsmul ℂ H V
  let := (Hopf.frobeniusSchurIndicator_two_eq_zero_iff_proved ρ h).1
  rw [indicator_eq]
  simpa only [invariant_iff] using
    Hopf.frobeniusSchurIndicator_two_mem_and_eq_neg_one_iff_proved ρ h

end CatLib.HigherIndicator
