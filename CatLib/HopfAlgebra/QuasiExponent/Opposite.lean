/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:14:28 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Dual
public import CatLib.HopfAlgebra.QuasiExponent.Tensor
public import CatLib.HopfAlgebra.QuasiExponent.Monodromy
public import CatLib.HopfAlgebra.FiniteModuleRep.Opposite
public import CatLib.HopfAlgebra.QuantumDouble.OppositeBidual
public import CatLib.CategoryTheory.Monoidal.Centralizer.PeriodReverse

/-! # Exponents under opposite multiplication and reversed comultiplication -/

public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open CategoryTheory BraidingPeriod FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor

section
variable {A : Type u} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  (F : (FiniteModuleRep k H)ᴹᵒᵖ ⥤ FiniteModuleRep k A) [F.Monoidal] [F.IsEquivalence]

include F in
theorem reverse_period (n m : ℕ) :
    (monodromy k H ^ n - 1)^m = 0 ↔ (monodromy k A ^ n - 1)^m = 0 := by
  rw [← center_test, ← center_test, center_reverse_iff F]

include F in
theorem reverse_exponent : exponent k H = exponent k A := by
  have e (n : ℕ) : exponent k H ∣ n ↔ exponent k A ∣ n := by
    rw [← center_period, ← center_period, center_reverse_iff F]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

include F in
theorem reverse_invariant [CharZero k] : qexp k H = qexp k A := by
  have e (n : ℕ) : qexp k H ∣ n ↔ qexp k A ∣ n := by
    rw [monodromy_test, monodromy_test]
    exact exists_congr fun m => reverse_period k H F n m
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

theorem congr [CharZero k] (e : H ≃ₐc[k] A) : qexp k H = qexp k A :=
  Nat.dvd_antisymm (subalgebra k e.toBialgHom e.injective) (quotient k e.toBialgHom e.surjective)

end

variable [CharZero k]
local instance hopfOp : HopfAlgebra k Hᵐᵒᵖ := MulOpposite.hopfAlgebra (finite_antipode_bijective k H)
local instance finiteOp : FiniteDimensional k Hᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := H))

theorem opposite : qexp k Hᵐᵒᵖ = qexp k H :=
  (reverse_invariant k H (oppositeEquivalence (finite_antipode_bijective k H)).inverse).symm

local instance hopfCo : HopfAlgebra k (Coopposite H) := Coopposite.hopfAlgebra (finite_antipode_bijective k H)
local instance finiteCo : FiniteDimensional k (Coopposite H) := Module.Finite.equiv (Coopposite.equiv k H)

theorem coopposite : qexp k (Coopposite H) = qexp k H :=
  (reverse_invariant k H (cooppositeEquivalence k H).inverse).symm

local notation "D" => WithConv (Module.Dual k H)
local notation "W" => WithConv (Module.Dual k (D))
local instance copD : HopfAlgebra k (D) := dualCopHopfAlgebra k H
local instance finiteD : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
local instance ordinaryW : HopfAlgebra k (W) := dualHopfAlgebra k (D)
local instance finiteW : FiniteDimensional k (W) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k (D))).symm

/-- Etingof–Gelaki Proposition 2.5(7). The ordinary dual of H*cop is Hᵒᵖ. -/
theorem dual_cop : qexp k (D) = qexp k H :=
  (dual k (D)).symm.trans ((congr k Hᵐᵒᵖ (oppositeBidual k H)).symm.trans (opposite k H))

end CatLib.QuasiExponent
