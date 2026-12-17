/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:22:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.G2Specialization
public import CatLib.Modular.WZW.Realizable

/-! # Simple highest modules for all G₂ alcove labels

The seven-dimensional representation supplies node one. Its exterior
tensor at the short node supplies the remaining fundamental weight.
Taking tensor products and passing to simple constituents gives all
alcove labels, including at level zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
variable {k : ℕ}

namespace DynkinType

/-- The seven-dimensional module at the WZW parameter. -/
def seven (k : ℕ) : G₂.WeightModules k := G2Vector.seven (G₂.quantumDatum k) rfl

theorem realizable_fundamental_G₂ (k : ℕ) (i : Fin 2) :
    Realizable (G₂.quantumDatum k) (Pi.single i 1) :=
  G2Vector.realizable_fundamental (G₂.quantumDatum k) rfl i

end DynkinType

namespace Weight
variable (a : Weight .G₂ k)

theorem realizable_G₂ : Realizable (DynkinType.G₂.quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i _ => DynkinType.realizable_fundamental_G₂ k i

theorem highestVector_ne_zero_G₂ : a.highestVector ≠ 0 :=
  a.realizable_G₂.highestVector_ne_zero

theorem exists_simple_G₂ :
    ∃ X : DynkinType.G₂.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_G₂.simple

end Weight
end CatLib.WZW
