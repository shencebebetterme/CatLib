/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-27 13:56:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.TypeA
public import CatLib.HopfAlgebra.Quantum.Presentation

/-! # The simply laced quantum datum of type A -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Datum

variable {k : Type*} [Field k] (q : kˣ)

/-- The datum of type A with every symmetrizer equal to one. -/
def typeA (m : ℕ) (ok : (q:k) ≠ (q:k)⁻¹) : Datum k (Fin m) where
  toCartanDatum := CartanDatum.typeA m
  q := q
  admissible _ := by simpa [CartanDatum.typeA] using ok

@[simp]
theorem typeA_toCartanDatum (m : ℕ) (ok : (q:k) ≠ (q:k)⁻¹) :
    (typeA q m ok).toCartanDatum = CartanDatum.typeA m := rfl

end CatLib.QuantumGroup.Datum
