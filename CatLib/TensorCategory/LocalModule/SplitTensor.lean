/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The tensor product of local modules over a separable algebra is a split coequalizer.
-/
public import CatLib.TensorCategory.Bimodule.FreeRetract
public import CatLib.TensorCategory.LocalModule.Braided
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

@[expose] public section
/-!
# Tensor products over a separable algebra split

The tensor product over `A` of two local modules `M` and `N` is the coequalizer of the two actions
of `A` on `M ⊗ N`. If `A` is separable and idempotents split, the pair of actions has a split
coequalizer, so every functor preserves the tensor product over `A`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits CatLib.TensorCategory

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false
open CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- For a separable algebra `A` the two actions of `A` on the tensor product of two local modules
have a split coequalizer. -/
theorem hasSplitCoequalizer_tensor [IsIdempotentComplete C] (hA : IsSeparableAlgebraObject A)
    (M N : LocalModules A) : HasSplitCoequalizer (M.obj.a ▷ N.obj.A)
      ((α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a)) := by
  obtain ⟨i, hi, hl, -⟩ := CatLib.TensorCategory.Bimod.exists_section_actLeft (A := ⟨A⟩) (B := ⟨A⟩) hA (RightModules.braidedBimodule (Mon.mk A) N.obj)
  change N.obj.A ⟶ A ⊗ N.obj.A at i
  change i ≫ (β_ A N.obj.A).hom ≫ N.obj.a = 𝟙 N.obj.A at hi
  change ((β_ A N.obj.A).hom ≫ N.obj.a) ≫ i =
    A ◁ i ≫ (α_ A A N.obj.A).inv ≫ MonObj.mul ▷ N.obj.A at hl
  let f : (M.obj.A ⊗ A) ⊗ N.obj.A ⟶ M.obj.A ⊗ N.obj.A := M.obj.a ▷ N.obj.A
  let g := (α_ M.obj.A A N.obj.A).hom ≫ M.obj.A ◁ ((β_ A N.obj.A).hom ≫ N.obj.a)
  let t := M.obj.A ◁ i ≫ (α_ M.obj.A A N.obj.A).inv
  have ht : t ≫ g = 𝟙 _ := by
    simp only [t, g, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, hi, MonoidalCategory.whiskerLeft_id]
  have hM : M.obj.a ▷ A ≫ M.obj.a = (α_ M.obj.A A A).hom ≫ M.obj.A ◁ MonObj.mul ≫ M.obj.a := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  have hq : f ≫ t ≫ f = g ≫ t ≫ f := by
    simp only [t, f, g, Category.assoc]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, hl, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hM]
    monoidal
  obtain ⟨Z, j, p, hj, hp⟩ := IsIdempotentComplete.idempotents_split _ (t ≫ f)
    (by rw [Category.assoc, hq, ← Category.assoc t g, ht, Category.id_comp])
  have h {W : C} (x : W ⟶ M.obj.A ⊗ N.obj.A) : x ≫ p = x ≫ t ≫ f ≫ p := by
    rw [← reassoc_of% hp, hj, Category.comp_id]
  exact ⟨Z, p, ⟨IsSplitCoequalizer.mk j t ((h f).trans (((reassoc_of% hq) p).trans (h g).symm)) hj ht
    hp.symm⟩⟩

end CatLib.LocalModules
