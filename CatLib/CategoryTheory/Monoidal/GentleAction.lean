/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:45:31 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # When a map from the tensor unit acts as a unit

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
4.3 and 6.3–6.4. In an associative action, a semigroup map from the
tensor unit acts idempotently. Monicity of this action suffices to make it
unital. The unit laws then extend from multiplication to any epic action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {M X : C}
  {m : M ⊗ M ⟶ M} {e : 𝟙_ C ⟶ M}

/-- Kock 4.3–4.4. Both actions on the semigroup itself are monic, and
the arrow from the unit preserves multiplication. -/
structure GentleUnit (m : M ⊗ M ⟶ M) (e : 𝟙_ C ⟶ M) : Prop where
  mul : (e ⊗ₘ e) ≫ m = (λ_ (𝟙_ C)).hom ≫ e
  left : Mono (e ▷ M ≫ m)
  right : Mono (M ◁ e ≫ m)

namespace GentleUnit

section Left
variable (a : M ⊗ X ⟶ X)
  (ha : m ▷ X ≫ a = (α_ M M X).hom ≫ M ◁ a ≫ a)
include ha

omit ha in
/-- This identity follows from the associativity of the action. -/
private theorem left_step (e : 𝟙_ C ⟶ M)
    (h : m ▷ X ≫ a = (α_ M M X).hom ≫ M ◁ a ≫ a) :
    (e ▷ M ≫ m) ▷ X ≫ a = (α_ (𝟙_ C) M X).hom ≫ 𝟙_ C ◁ a ≫ e ▷ X ≫ a := by
  rw [comp_whiskerRight, Category.assoc, h, associator_naturality_left_assoc, whisker_exchange_assoc]

/-- A monic action of the image of the unit is the left unitor. -/
theorem left_of_mono (mul : (e ⊗ₘ e) ≫ m = (λ_ (𝟙_ C)).hom ≫ e)
    (mono : Mono (e ▷ X ≫ a)) : e ▷ X ≫ a = (λ_ X).hom := by
  apply (whiskerLeft_iff _ _).mp
  apply (cancel_epi (α_ (𝟙_ C) (𝟙_ C) X).hom).mp
  rw [triangle, ← unitors_equal]
  apply (cancel_mono (e ▷ X ≫ a)).mp
  rw [Category.assoc, whiskerLeft_comp, Category.assoc,
    ← associator_naturality_middle_assoc, ← left_step a e ha, ← comp_whiskerRight_assoc,
    ← Category.assoc (𝟙_ C ◁ e), ← tensorHom_def', mul, comp_whiskerRight, Category.assoc]

/-- An epic associative left action is unital as soon as multiplication is. -/
theorem left_of_epi (h : e ▷ M ≫ m = (λ_ M).hom) [Epi a] : e ▷ X ≫ a = (λ_ X).hom := by
  have t := left_step a e ha
  rw [h, leftUnitor_whiskerRight, Category.assoc, cancel_epi,
    ← leftUnitor_naturality] at t
  have : Epi (𝟙_ C ◁ a) := by rw [id_whiskerLeft]; infer_instance
  exact (cancel_epi _).mp t.symm

end Left

section Right
variable (a : X ⊗ M ⟶ X)
  (ha : a ▷ M ≫ a = (α_ X M M).hom ≫ X ◁ m ≫ a)
include ha

omit ha in
private theorem right_step (e : 𝟙_ C ⟶ M)
    (h : a ▷ M ≫ a = (α_ X M M).hom ≫ X ◁ m ≫ a) :
    a ▷ 𝟙_ C ≫ X ◁ e ≫ a = (α_ X M (𝟙_ C)).hom ≫ X ◁ (M ◁ e ≫ m) ≫ a := by
  rw [← whisker_exchange_assoc, h, associator_naturality_right_assoc, whiskerLeft_comp, Category.assoc]

/-- A monic action of the image of the unit is the right unitor. -/
theorem right_of_mono (mul : (e ⊗ₘ e) ≫ m = (λ_ (𝟙_ C)).hom ≫ e)
    (mono : Mono (X ◁ e ≫ a)) : X ◁ e ≫ a = (ρ_ X).hom := by
  apply (whiskerRight_iff _ _).mp
  apply (cancel_mono (X ◁ e ≫ a)).mp
  rw [comp_whiskerRight, Category.assoc, right_step a e ha, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← Category.assoc (e ▷ 𝟙_ C), ← tensorHom_def, mul,
    whiskerLeft_comp, Category.assoc, triangle_assoc]

/-- An epic associative right action is unital as soon as multiplication is. -/
theorem right_of_epi (h : M ◁ e ≫ m = (ρ_ M).hom) [Epi a] : X ◁ e ≫ a = (ρ_ X).hom := by
  have t := right_step a e ha
  rw [h, ← rightUnitor_tensor_hom_assoc, ← rightUnitor_naturality] at t
  have : Epi (a ▷ 𝟙_ C) := by rw [whiskerRight_id]; infer_instance
  exact (cancel_epi _).mp t

end Right

/-- Kock 6.3. No epicity or tensor preservation of monomorphisms is needed. -/
theorem unit_laws (h : GentleUnit m e)
    (assoc : m ▷ M ≫ m = (α_ M M M).hom ≫ M ◁ m ≫ m) :
    e ▷ M ≫ m = (λ_ M).hom ∧ M ◁ e ≫ m = (ρ_ M).hom :=
  ⟨left_of_mono m assoc h.mul h.left, right_of_mono m assoc h.mul h.right⟩

/-- Kock 3.10 and the easy half of 4.5. -/
theorem of_unit_laws (hl : e ▷ M ≫ m = (λ_ M).hom) (hr : M ◁ e ≫ m = (ρ_ M).hom) :
    GentleUnit m e where
  mul := by rw [tensorHom_def', Category.assoc, hl, leftUnitor_naturality]
  left := by rw [hl]; infer_instance
  right := by rw [hr]; infer_instance

end GentleUnit
end CatLib
