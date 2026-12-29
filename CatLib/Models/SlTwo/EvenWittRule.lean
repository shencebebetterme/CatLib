/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:53 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenWitt
public import CatLib.Models.SlTwo.EvenTwistCoordinates
public import CatLib.FusionCategory.Witt.PrimitiveForms

/-! # Primitive twist coordinates for the odd-level adjoint SU(2) rules -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.EvenWitt
open CategoryTheory Witt FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

/-- Weight two measures the fourth power of the braid parameter.
This power is invertible modulo the odd conductor. -/
theorem primitiveRule :
    PrimitiveRule (family odd pos) (evenTable ℓ) ⟨1,by omega⟩ 4 where
  coprime := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : (ℓ+2)%2 = 1))).pow_left 2
  realizes z := relabels_iff_exists_categoryTable.mpr ⟨_,table odd pos z⟩
  nondegenerate _ _ _ e h := even_nondegenerate odd pos e h
  ribbons C _ _ e h := by
    let := even_unique_pivot odd e h
    let := RibbonStructure.subsingleton_of_unique_pivot C
    exact ⟨uniqueOfSubsingleton (even_unique_ribbon odd pos e h).exists.choose⟩
  property X h := by
    obtain ⟨e,w⟩ := h.exists_categoryTable
    exact even_propertyS odd pos e w
  measure _ e h r := ⟨_,class_eq odd pos e h,even_twist_two odd pos e h r⟩

end CatLib.SlTwo.EvenWitt
