/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorPermutation
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # Interleaving tensor powers

Under the canonical isomorphism between (X ⊗ Y)ⁿ and Xⁿ ⊗ Yⁿ,
each adjacent permutation acts diagonally.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorPermutation
open CategoryTheory MonoidalCategory AlternatingPower InvolutiveCrossing
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Separate the X and Y factors of each tensor pair. -/
def separate (X Y : C) : ∀ n, obj (X ⊗ Y) n ≅ obj X n ⊗ obj Y n
  | 0 => (λ_ (𝟙_ C)).symm
  | n+1 => whiskerRightIso (separate X Y n) (X ⊗ Y) ≪≫
    Functor.Monoidal.μIso (tensor C) (obj X n,obj Y n) (X,Y)

/-- One crossing of pairs gives one crossing on each factor. -/
theorem pair_swap (V W X Y : C) :
    rightSwap (X ⊗ Y) (V ⊗ W) ≫ tensorμ V W X Y ▷ (X ⊗ Y) ≫
        tensorμ (V ⊗ X) (W ⊗ Y) X Y =
      tensorμ V W X Y ▷ (X ⊗ Y) ≫ tensorμ (V ⊗ X) (W ⊗ Y) X Y ≫
        (rightSwap X V ⊗ₘ rightSwap Y W) := by
  apply (cancel_mono ((α_ V X X).hom ⊗ₘ (α_ W Y Y).hom)).mp
  rw [Category.assoc, Category.assoc, tensor_associativity, Category.assoc,
    Category.assoc, tensorHom_comp_tensorHom]
  unfold rightSwap
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom, tensor_associativity_assoc, ← tensorμ_natural_right,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    tensorμ_braiding_of_centralizes X Y X Y
      (SymmetricCategory.braiding_swap_eq_inv_braiding X Y)]

theorem separate_adjacent (X Y : C) (n i : ℕ) (hi : i+1 < n) :
    (tensorCrossing (X ⊗ Y)).adjacent (𝟙_ C) n i ≫ (separate X Y n).hom =
      (separate X Y n).hom ≫ ((tensorCrossing X).adjacent (𝟙_ C) n i ⊗ₘ
        (tensorCrossing Y).adjacent (𝟙_ C) n i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i =>
      change (tensorCrossing _).adjacent _ n i ▷ _ ≫ (separate X Y n).hom ▷ _ ≫
          tensorμ _ _ X Y =
        ((separate X Y n).hom ▷ _ ≫ tensorμ _ _ X Y) ≫
          ((tensorCrossing X).adjacent _ n i ▷ X ⊗ₘ (tensorCrossing Y).adjacent _ n i ▷ Y)
      rw [← comp_whiskerRight_assoc, ih i (by omega), comp_whiskerRight, Category.assoc,
        tensorμ_natural_left, Category.assoc]
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let c := (separate X Y n).hom
        let a := tensorμ (obj X n) (obj Y n) X Y
        have h := (tensorCrossing (X ⊗ Y)).natural c
        change (c ▷ _) ▷ _ ≫ rightSwap _ _ = rightSwap _ _ ≫ (c ▷ _) ▷ _ at h
        change rightSwap _ _ ≫ (c ▷ _ ≫ a) ▷ _ ≫ tensorμ _ _ X Y =
          ((c ▷ _ ≫ a) ▷ _ ≫ tensorμ _ _ X Y) ≫ (rightSwap X _ ⊗ₘ rightSwap Y _)
        unfold a
        rw [comp_whiskerRight, Category.assoc, ← Category.assoc, ← h, Category.assoc,
          pair_swap, Category.assoc, Category.assoc]

end CatLib.TensorPermutation
