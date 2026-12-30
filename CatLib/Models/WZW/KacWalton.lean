/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:36:48 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes
public import CatLib.Modular.WZW.AffineRacah

/-! # Classical and affine tensor multiplicities in the WZW model

Before folding, the classical multiplicities are already realized as
dimensions of intertwiner spaces at the sum of the two input levels.
After folding, the same weights compute tensor products in the category
at the original level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)
local notation "K" => t.level a.val + t.level b.val

/-- Classical tensor coefficients are the intertwiner dimensions at a
level large enough to contain the full tensor product. -/
theorem classicalMultiplicity_finrank (d : Weight t (K)) :
    let m := quantumModel t (K)
    let x : Weight t (K) := ⟨a.val, Nat.le_add_right _ _⟩
    let y : Weight t (K) := ⟨b.val, Nat.le_add_left _ _⟩
    a.classicalMultiplicity b d.val = Module.finrank ℂ (m.line d ⟶ m.line x ⊗ m.line y) := by
  apply Nat.cast_injective (R := ℂ)
  rw [Weight.cast_classicalMultiplicity, a.racah_eq_verlinde b d, quantumModel_verlinde_finrank]

/-- Actual tensor multiplicities in the native quantum-group category.
The support is finite by `Weight.affineRacah_finite`. -/
theorem quantumModel_kacWalton :
    let m := quantumModel t k
    (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℤ) =
      ∑ᶠ p : t.AffineIndex, t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast, ← quantumModel_verlinde_finrank]
  exact a.kacWalton_finsum b c

end CatLib.WZW
