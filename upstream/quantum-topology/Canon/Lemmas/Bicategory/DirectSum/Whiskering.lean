/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Direct sums of 1-morphisms and composition, in a bicategory with additive whiskering.
-/
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Direct sums of 1-morphisms and composition -/

namespace CategoryTheory

open Limits

universe w v u v' u'

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Left

variable (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
  f ◁ (η + θ) = f ◁ η + f ◁ θ)

include hl

/-- If whiskering on the left is additive, it carries the zero 2-morphism to zero. -/
theorem whiskerLeft_zero_of_add {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := hl f (0 : g ⟶ h) 0
  rwa [add_zero, left_eq_add] at this

/-- If whiskering on the left is additive, a composite `f ≫ g` with `g` a zero 1-morphism is a
zero 1-morphism. -/
theorem isZero_comp_right_of_add {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero g).1 hg,
    whiskerLeft_zero_of_add hl]

end Left

section Right

variable (hr : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
  (η + θ) ▷ h = η ▷ h + θ ▷ h)

include hr

/-- If whiskering on the right is additive, it carries the zero 2-morphism to zero. -/
theorem zero_whiskerRight_of_add {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  have := hr (0 : f ⟶ g) 0 h
  rwa [add_zero, left_eq_add] at this

/-- If whiskering on the right is additive, composition with `h` after carries a binary bicone
on `P` and `Q` to one on `P ≫ h` and `Q ≫ h`. -/
def whiskerRightBinaryBicone {a b c : B} {P Q : a ⟶ b} (t : BinaryBicone P Q) (h : b ⟶ c) :
    BinaryBicone (P ≫ h) (Q ≫ h) where
  pt := t.pt ≫ h
  fst := t.fst ▷ h
  snd := t.snd ▷ h
  inl := t.inl ▷ h
  inr := t.inr ▷ h
  inl_fst := by rw [← comp_whiskerRight, t.inl_fst, id_whiskerRight]
  inl_snd := by rw [← comp_whiskerRight, t.inl_snd, zero_whiskerRight_of_add hr]
  inr_fst := by rw [← comp_whiskerRight, t.inr_fst, zero_whiskerRight_of_add hr]
  inr_snd := by rw [← comp_whiskerRight, t.inr_snd, id_whiskerRight]

/-- If whiskering on the right is additive, composition with `h` after carries a direct sum of
`P` and `Q` to a direct sum of `P ≫ h` and `Q ≫ h`. -/
def whiskerRightBinaryBiconeIsBilimit {a b c : B} {P Q : a ⟶ b} {t : BinaryBicone P Q}
    (ht : t.IsBilimit) (h : b ⟶ c) : (whiskerRightBinaryBicone hr t h).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change t.fst ▷ h ≫ t.inl ▷ h + t.snd ▷ h ≫ t.inr ▷ h = 𝟙 (t.pt ≫ h)
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← hr, IsBilimit.binary_total ht, id_whiskerRight])

/-- If whiskering on the right is additive, composition distributes over direct sums of
1-morphisms on the left: `(P ⊞ Q) ≫ h ≅ (P ≫ h) ⊞ (Q ≫ h)`. -/
noncomputable def biprodWhiskerRightIso {a b c : B} (P Q : a ⟶ b) (h : b ⟶ c)
    [HasBinaryBiproduct P Q] [HasBinaryBiproduct (P ≫ h) (Q ≫ h)] :
    (P ⊞ Q) ≫ h ≅ (P ≫ h) ⊞ (Q ≫ h) :=
  biprod.uniqueUpToIso _ _
    (whiskerRightBinaryBiconeIsBilimit hr (BinaryBiproduct.isBilimit P Q) h)

end Right

end Bicategory

end CategoryTheory
