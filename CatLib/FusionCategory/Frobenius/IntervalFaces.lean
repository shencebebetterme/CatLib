/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:44:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalBlock
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The endpoint faces are fixed by complementary twists

Group the four slots in pairs. Sliding the twist to the complementary
pair on invariants allows either multiplication to absorb it. At zero,
pivotal rotation first brings the pair across the cut together.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (δ : B ⊗ B ⟶ B ⊗ B)
local notation "X" => (B ⊗ B)

/-- The middle pair of the chain order (e,a,b,c). -/
def twistZero : (X ⊗ B) ⊗ B ⟶ (X ⊗ B) ⊗ B :=
  ((α_ B B B).hom ≫ B ◁ δ ≫ (α_ B B B).inv) ▷ B

/-- The initial pair of the chain order (e,a,b,c). -/
def twistOne : (X ⊗ B) ⊗ B ⟶ (X ⊗ B) ⊗ B :=
  (α_ X B B).hom ≫ δ ▷ X ≫ (α_ X B B).inv

variable (hδ : δ ≫ μ[B] = μ[B])
    (hs : ∀ z : 𝟙_ C ⟶ (B ⊗ B) ⊗ (B ⊗ B), z ≫ δ ▷ (B ⊗ B) = z ≫ (B ⊗ B) ◁ δ)

include hδ in
theorem zero_middle : twistZero B δ ≫ right B B ▷ B = right B B ▷ B := by
  rw [twistZero, ← comp_whiskerRight, right, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp, hδ]

include hδ in
theorem one_first : twistOne B δ ≫ μ[B] ▷ B ▷ B = μ[B] ▷ B ▷ B := by
  rw [twistOne, Category.assoc, Category.assoc, ← associator_inv_naturality_left,
    ← comp_whiskerRight_assoc, hδ, ← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

include hδ hs in
theorem one_last (z : ChainsThree B) :
    (z ≫ twistOne B δ) ≫ right B X = z ≫ right B X := by
  have h := hs (z ≫ (α_ X B B).hom)
  rw [Category.assoc, Category.assoc] at h
  rw [twistOne, right, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc (α_ X B B).hom, ← Category.assoc, h]
  rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, hδ]

variable [Preadditive C] {k : Type} [Field k] [Linear k C] (p : Rotation k C)

include hδ hs in
theorem zero_cyclic (z : ChainsThree B) :
    p.rot (X ⊗ B) B (z ≫ twistZero B δ) ≫ extend B (extend B μ[B]) =
      p.rot (X ⊗ B) B z ≫ extend B (extend B μ[B]) := by
  let w := p.rot (X ⊗ B) B z
  let t := B ◁ (α_ B B B).hom ≫ (α_ B B X).inv
  have m : extend B (extend B μ[B]) = t ≫ μ[B] ▷ X ≫ (α_ B B B).inv := by
    unfold extend t
    monoidal
  have he : B ◁ ((α_ B B B).hom ≫ B ◁ δ ≫ (α_ B B B).inv) ≫ t = t ≫ X ◁ δ := by
    unfold t
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc B (α_ B B B).inv, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp, associator_inv_naturality_right]
  rw [twistZero, p.first, m]
  change (w ≫ _) ≫ _ = w ≫ _
  rw [Category.assoc, ← Category.assoc _ t, he, Category.assoc, ← Category.assoc w,
    ← Category.assoc, ← hs, Category.assoc, ← comp_whiskerRight_assoc, hδ, Category.assoc]

include hδ hs in
theorem atZero_fixed (z : ChainsThree B) :
    atZero B p (z ≫ twistZero B δ) = atZero B p z := by
  change (z ≫ twistZero B δ) ≫ right B B ▷ B +
    (p.rot (X ⊗ B) B (z ≫ twistZero B δ) ≫ extend B (extend B μ[B])) =
    z ≫ right B B ▷ B + (p.rot (X ⊗ B) B z ≫ extend B (extend B μ[B]))
  rw [zero_cyclic B δ hδ hs, Category.assoc, zero_middle B δ hδ]

include hδ hs in
theorem atOne_fixed (k : Type) [Field k] [Linear k C] (z : ChainsThree B) :
    atOne B k (z ≫ twistOne B δ) = atOne B k z := by
  change (z ≫ twistOne B δ) ≫ μ[B] ▷ B ▷ B + (z ≫ twistOne B δ) ≫ right B X =
    z ≫ μ[B] ▷ B ▷ B + z ≫ right B X
  rw [one_last B δ hδ hs, Category.assoc, one_first B δ hδ]

end CatLib.Frobenius.Hochschild
