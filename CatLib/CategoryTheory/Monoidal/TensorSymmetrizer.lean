/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:29:33 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Symmetrizer
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Young projectors for a single row or column

The endofunctor `V ↦ V ⊗ X` has an involutive crossing by symmetry on the
last two factors. The projectors on its powers give `Symⁿ X` and `⋀ⁿ X`
as direct summands whenever `n!` is invertible and idempotents split.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Interchange the last two factors of `(V ⊗ X) ⊗ X`. -/
def rightSwap (X V : C) : (V ⊗ X) ⊗ X ⟶ (V ⊗ X) ⊗ X :=
  (α_ V X X).hom ≫ V ◁ (β_ X X).hom ≫ (α_ V X X).inv

theorem rightSwap_braid (X V : C) :
    rightSwap X (V ⊗ X) ≫ rightSwap X V ▷ X ≫ rightSwap X (V ⊗ X) =
    rightSwap X V ▷ X ≫ rightSwap X (V ⊗ X) ≫ rightSwap X V ▷ X := by
  let a := (α_ (V ⊗ X) X X).hom ≫ (α_ V X (X ⊗ X)).hom
  let b := (α_ V X (X ⊗ X)).inv ≫ (α_ (V ⊗ X) X X).inv
  have h := congrArg (fun f => a ≫ V ◁ f ≫ b) (yang_baxter X X X).symm
  dsimp only [a, b] at h
  unfold rightSwap
  convert h using 1 <;> monoidal

/-- The symmetry of `C` gives an involutive Yang–Baxter operator on `- ⊗ X`. -/
def tensorCrossing (X : C) : InvolutiveCrossing (tensorRight X) where
  swap := rightSwap X
  natural f := by
    change (f ▷ X) ▷ X ≫ _ = _ ≫ (f ▷ X) ▷ X
    rw [rightSwap, rightSwap, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left]
    simp only [Category.assoc]
  square V := by
    simp only [rightSwap, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  braid := rightSwap_braid X

variable [Preadditive C] [MonoidalPreadditive C] (k : Type*) [Field k] [Linear k C]

/-- On the left-associated tensor power `((𝟙 ⊗ X) ⊗ ⋯) ⊗ X`, average all permutations. -/
abbrev symmetrizer (X : C) (n : ℕ) := (tensorCrossing X).projector (𝟙_ C) k n

/-- The average weighted by the sign character `σ ↦ sign σ`. -/
abbrev antisymmetrizer (X : C) (n : ℕ) := (tensorCrossing X).neg.projector (𝟙_ C) k n

end CatLib
