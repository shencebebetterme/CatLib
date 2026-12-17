/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:17:33 +08:00
-/
module

public import CatLib.HopfAlgebra.LarsonRadfordInvolutive
public import CatLib.HopfAlgebra.IntegralPairingTrace

/-! # Semisimplicity, cosemisimplicity and involutivity

Larson and Radford, *Finite-dimensional cosemisimple Hopf algebras in
characteristic 0 are semisimple* (1988). Apply involutivity to the
coopposite dual, then detect `S² = 1` on the original Hopf algebra by
evaluation. The trace criterion gives semisimplicity of all finite modules.
-/

@[expose] public section
namespace CatLib.IntegralPairing
open Module HopfAlgebra WithConv QuantumDouble
open scoped RingTheory.LinearMap
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

/-- An involutory antipode on the coopposite dual detects `S² = id`
because the dual action is `φ ↦ φ ∘ S⁻¹`. -/
theorem antipode_sq_of_dualCop
    (h : ∀ φ : D, dualCopAntipode k H (dualCopAntipode k H φ) = φ) :
    antipode k (A := H) ^ 2 = 1 := by
  apply LinearMap.ext
  intro x
  change antipode k (antipode k x) = x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [map_sub, sub_eq_zero]
  change (toConv f).ofConv (antipode k (antipode k x)) = f x
  exact (congrArg (fun ψ : D => ψ.ofConv (antipode k (antipode k x)))
    (h (toConv f))).symm.trans (by simp)

variable [CharZero k]

/-- Cosemisimplicity implies `S² = id` over any characteristic-zero field. -/
theorem antipode_sq_of_cosemisimple (h : IsCosemisimpleCoalgebra k H) :
    antipode k (A := H) ^ 2 = 1 := by
  let := dualCopHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  let : IsArtinianRing D := IsArtinianRing.of_finite k D
  have : IsSemisimpleRing D :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr ((cosemisimple_iff_jacobson_eq_bot k H).mp h)
  exact antipode_sq_of_dualCop k H (fun φ => LinearMap.congr_fun (antipode_sq_eq_one k D) φ)

/-- In characteristic zero, `S² = id` gives semisimplicity on both sides
by the nonzero trace `dim H`. -/
theorem semisimple_pair_of_involutive (h : antipode k (A := H) ^ 2 = 1) :
    IsSemisimpleRing H ∧ IsCosemisimpleCoalgebra k H := by
  have : Nontrivial H := ⟨0, 1, fun e => zero_ne_one (α := k) (by
    simpa using congrArg (Bialgebra.counitAlgHom k H) e)⟩
  apply (larson_radford k H).mpr
  rw [h, LinearMap.trace_one]
  exact_mod_cast (Module.finrank_pos (R := k) (M := H)).ne'

/-- In characteristic zero the involutivity condition is equivalent to
cosemisimplicity since `tr S² = dim H ≠ 0` when `S² = id`. -/
theorem cosemisimple_iff_involutive :
    IsCosemisimpleCoalgebra k H ↔ antipode k (A := H) ^ 2 = 1 := by
  exact ⟨antipode_sq_of_cosemisimple k H, fun h => (semisimple_pair_of_involutive k H h).2⟩

/-- The coalgebra is cosemisimple if and only if each finite-dimensional
left representation decomposes as a finite biproduct of simples. -/
theorem cosemisimple_iff_semisimple_representations :
    IsCosemisimpleCoalgebra k H ↔ ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X := by
  rw [← (QuasiBialgebra.ofBialgebra_isQuasiHopf k H).semisimple_iff_rep,
    cosemisimple_iff_involutive]
  exact ⟨fun h => (semisimple_pair_of_involutive k H h).1, fun _ => antipode_sq_eq_one k H⟩

end CatLib.IntegralPairing
