/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:17:02 +08:00
-/
module

public import CatLib.TwoCategory.Center.Transparency
public import CatLib.TwoCategory.Pairing.Characters
public import CatLib.TwoCategory.Pairing.Trace

/-! # Character probes of a scalar center

With complex invertible scalars the 1-endomorphisms of the tensor
unit are precisely the complex characters of the label group.
Pasting the two center pseudonaturality squares gives the entry of
the evaluation pairing. For finite abelian groups these probes detect
the label, and the tensor law then detects the cocycle class.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [CommGroup A]
local notation "U" => Additive ℂˣ
set_option maxHeartbeats 700000

/-- Unit of the scalar center with complex invertible 2-cells. -/
abbrev complexUnit (A : Type*) [CommGroup A] : Z₁ A U := gray.unit

/-- Regard a complex character as an additive map with invertible values. -/
def liftCharacter (χ : AddChar (Additive A) ℂ) : Additive A →+ U where
  toFun a := Additive.ofMul (χ.val_isUnit a).unit
  map_zero' := congrArg Additive.ofMul (Units.ext χ.map_zero_eq_one)
  map_add' a b := congrArg Additive.ofMul (Units.ext (χ.map_add_eq_mul a b))

/-- Every scalar gauge at the unit is a character. -/
def readCharacter (p : (complexUnit A) ⟶ (complexUnit A)) : AddChar (Additive A) ℂ where
  toFun a := (p.cmp () () a.toMul).toMul.val
  map_zero_eq_one' := congrArg (fun k : U => k.toMul.val) (p.unit ())
  map_add_eq_mul' a b := by
    have h := p.square () () () a.toMul b.toMul
    change 0 + p.cmp () () (a.toMul * b.toMul) =
      p.cmp () () a.toMul + p.cmp () () b.toMul + 0 at h
    rw [zero_add, add_zero] at h
    exact congrArg (fun k : U => k.toMul.val) h

/-- Identify the actual particle labels in the scalar center. -/
def particleEquiv :
    AddChar (Additive A) ℂ ≃ ((complexUnit A) ⟶ (complexUnit A)) where
  toFun χ := characterGauge _ (liftCharacter χ)
  invFun := readCharacter
  left_inv χ := by ext; rfl
  right_inv p := by
    apply Gauge.ext
    funext i j a
    cases i
    cases j
    exact congrArg Additive.ofMul (Units.ext rfl)

/-- The pasted double slide of an arbitrary unit endomorphism agrees
with the closed framed pairing in the pointed model. -/
theorem doubleSlide_eq_framedS (X : Z₁ A U) (p : (complexUnit A) ⟶ (complexUnit A)) :
    ((Gray.Crossing.paste (positive.slide (𝟙 X) p)
      (positive.slide p (𝟙 X))).hom.app ()).toMul.val =
        Pairing.framedS AddChar.doubleDualEmb (Additive.ofMul X.label.val) (readCharacter p) := by
  rw [paste_value, Pairing.framedS_eq]
  change (0 + p.cmp () () X.label.val).toMul.val = (p.cmp () () X.label.val).toMul.val
  rw [zero_add]

/-- Complex characters separate elements of a finite abelian group. -/
theorem complex_separates (A : Type*) [CommGroup A] [Finite A] : Separates A U := by
  intro a h
  change Additive.ofMul a = 0
  apply AddChar.forall_apply_eq_zero.mp
  intro χ
  exact congrArg (fun k : U => k.toMul.val) (h (liftCharacter χ))

/-- Object-level nondegeneracy of the center with complex scalar 2-cells. -/
theorem complex_transparent_iff [Finite A] (X : Z₁ A U) :
    Nonempty (Gray.Transparency (braiding (G := A) (K := U)) X) ↔
      Nonempty (Bicategory.Equivalence X (complexUnit A)) :=
  transparent_iff_equivalent_unit (complex_separates A) X

end CatLib.TwoCategory.HigherCenter
