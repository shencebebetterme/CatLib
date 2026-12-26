/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:41:04 +08:00
-/
module

public import CatLib.TensorCategory.Center.QuasiExponent
public import CatLib.HopfAlgebra.QuasiExponent.Monodromy
public import CatLib.HopfAlgebra.Exponent.Center

/-! # The categorical quasi-exponent of a Hopf representation category -/

public section
namespace CatLib.QuasiExponent
open CategoryTheory BraidingPeriod HopfExponent QuantumDouble FiniteModuleRep
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
universe u
variable (k H : Type u) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor

/-- Etingof's Proposition 6.1 over arbitrary characteristic-zero fields. -/
theorem categorical : quasiExponent (FiniteModuleRep k H) = qexp k H := by
  unfold quasiExponent leastPeriod
  apply IsLeast.csInf_eq
  have w (n : ℕ) : (∃ m, Holds (Center (FiniteModuleRep k H)) n m) ↔ qexp k H ∣ n := by
    rw [monodromy_test]
    exact exists_congr (center_test k H n)
  exact ⟨⟨positive k H,(w _).mpr dvd_rfl⟩,fun n h =>
    Nat.le_of_dvd h.1 ((w n).mp h.2)⟩

end CatLib.QuasiExponent
