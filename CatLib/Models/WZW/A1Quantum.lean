/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:06:10 +08:00
-/
module

public import CatLib.Models.WZW.A1Supported
public import CatLib.Models.WZW.A1Verlinde
public import CatLib.Modular.WZW.Premodular

/-! # The A₁ modular category from Lusztig modules

The objects are those in the semisimplification supported on the
`k+1` alcove classes. The braiding is induced by the divided-power
root series. Balancing computes its double-braid traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
local notation "A₁" => DynkinType.A 1 le_rfl
variable (k : ℕ)

/-- The dimensions of the quantum-group intertwiner spaces are the
Verlinde coefficients at the prescribed level. -/
theorem finrank_verlinde (a b c : Weight A₁ k) :
    (Module.finrank ℂ (line k c ⟶ line k a ⊗ line k b) : ℂ) = (A₁).verlinde k a b c := by
  rw [multiplicity, A1Step.verlinde]

/-- The quantum-group S-matrix in alcove order and unitary normalization. -/
theorem normalizedS :
    (A₁).normalizedS k (Weight.vacuum A₁ k) (Weight.vacuum A₁ k) •
        ((RibbonCategory.ribbon (C := Supported k)).sMatrix ℂ).submatrix (labels k) (labels k) =
      (A₁).normalizedS k :=
  (A₁).normalizedS_of_multiplicity k (labels k) (line k) (lineIso k)
    (twist_line k) (trace_line k) (finrank_verlinde k)

/-- The modular category obtained from the full weight-lattice quantum group. -/
@[instance_reducible] def modular : ModularTensorCategory ℂ (Supported k) :=
  (A₁).modularOfMultiplicity k (labels k) (line k) (lineIso k)
    (twist_line k) (trace_line k) (finrank_verlinde k)

end CatLib.WZW.A1Step
