/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:19:00 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Opposite
public import CatLib.HopfAlgebra.QuantumDouble.ScalarMonodromy
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import CatLib.TensorCategory.Center.BraidingPeriod

/-! # Invariance of the quasi-exponent under the Drinfeld double

Etingof–Gelaki Corollary 3.6 via the factorization of the center.
A nilpotence bound m on H gives the bound 2m−1 on its double.
-/

public section
namespace CatLib.QuasiExponent
open CategoryTheory BraidingPeriod FiniteModuleRep QuantumDouble HopfExponent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor
local notation "C" => FiniteModuleRep k H
local notation "B" => Presented k H

theorem double_test (n m : ℕ) :
    (monodromy k (B) ^ n - 1)^m = 0 ↔ Holds (Center (Center (C))) n m := by
  obtain ⟨e,_,m,_⟩ := center_fiberEquivalent k H
  rw [← center_test, center_iff e.functor]

theorem from_double {n m : ℕ} (e : (monodromy k (B) ^ n - 1)^m = 0) :
    (monodromy k H ^ n - 1)^m = 0 :=
  (center_test k H n m).mp (of_center k (Center (C)) ((double_test k H n m).mp e))

theorem to_double_split [IsAlgClosed k] {n m : ℕ} (e : (monodromy k H ^ n - 1)^m = 0) :
    (monodromy k (B) ^ n - 1)^(m+m-1) = 0 :=
  (double_test k H _ _).mpr (double_center k (C) ((center_test k H n m).mpr e))

/-- Descend the explicit nilpotence bound along the algebraic closure. -/
theorem to_double {n m : ℕ} (e : (monodromy k H ^ n - 1)^m = 0) :
    (monodromy k (B) ^ n - 1)^(m+m-1) = 0 :=
  (QuantumDouble.Scalar.double_iff k (AlgebraicClosure k) H _ _).mpr
    (to_double_split _ _ ((QuantumDouble.Scalar.monodromy_iff k (AlgebraicClosure k) H n m).mp e))

theorem exponent_double : exponent k (B) = exponent k H := by
  have t (n : ℕ) : exponent k (B) ∣ n ↔ exponent k H ∣ n := by
    rw [← center_period, ← center_period, center_test, center_test]
    exact ⟨from_double k H, fun h => to_double k H h⟩
  exact Nat.dvd_antisymm ((t _).mpr dvd_rfl) ((t _).mp dvd_rfl)

variable [CharZero k]

/-- Corollary 3.6 for the generators-and-relations presentation of the double. -/
theorem double : qexp k (B) = qexp k H := by
  have e (n : ℕ) : qexp k (B) ∣ n ↔ qexp k H ∣ n := by
    rw [monodromy_test, monodromy_test]
    exact ⟨fun ⟨m,h⟩ => ⟨m,from_double k H h⟩, fun ⟨m,h⟩ => ⟨m+m-1,to_double k H h⟩⟩
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

end CatLib.QuasiExponent
