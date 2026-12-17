/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:37:06 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Bracketings

/-! # Comparing the two associators on matrix entries -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits MonoidalCategory
set_option maxHeartbeats 1700000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d e u v : Weight)
local notation "R" => quantumRecoupling hq

/-- Cut the expansion at the prescribed intermediate output. -/
@[reassoc] theorem extract_assoc (h : channel b c v) :
    embed hq u c d ≫ embed hq a b u ▷ V hq c ≫ (α_ (V hq a) (V hq b) (V hq c)).hom ≫
      V hq a ◁ extract hq b c v =
    (R).coeff (label a) (label b) (label c) (label d) (label u) (label v) •
      embed hq a v d := by
  rw [← Category.assoc _ (α_ _ _ _).hom, ← Category.assoc, embed_assoc]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
  rw [Finset.sum_eq_single v]
  · simp [embed_extract hq b c v h]
  · intro j _ hj
    simp [embed_extract_off hq b c j v hj]
  simp

/-- On every admissible pair of paths, the transported associator
coincides with the reindexing map of the quantum tensor modules. -/
theorem associator_entry (h₁ : channel a b u) (h₂ : channel u c d)
    (h₃ : channel b c v) (h₄ : channel a v e) :
    embed hq u c d ≫ embed hq a b u ▷ V hq c ≫ (α_ (V hq a) (V hq b) (V hq c)).hom ≫
      V hq a ◁ extract hq b c v ≫ extract hq a v e =
    channelInc hq u c d ≫ appendInc hq a b c u ≫ (projectedAssoc hq a b c).hom ≫
      prependProj hq a b c v ≫ channelProj hq a v e := by
  rw [extract_assoc_assoc hq a b c d u v h₃, Linear.smul_comp]
  by_cases he : e = d
  · subst e
    rw [embed_extract hq a v d h₄, recoupling_in_quotient hq a b c d u v h₁ h₂ h₃ h₄]
  rw [embed_extract_off hq a v d e (Ne.symm he), smul_zero,
    projected_different_outputs hq a b c d e u v he]

end CatLib.VerlindeTwo.Summand
