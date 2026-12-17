/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:28 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Tensor
public import CatLib.TwoCategory.Pairing.Characters
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Crossings on the pointed skeleton

Use the convention that passing a surface `x` past a wire `q` contributes
`χ x q`, while the opposite direction contributes one. The braiding
has identity-labelled components. Its naturality 2-cells carry the
nontrivial data. The two hexagons reduce to the two character laws.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory Bicategory.Prod
open scoped Bicategory

variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)
local notation "B" => Surface A P

/-- A 2-isomorphism of coefficient `r` between identical labels. -/
def scale {x y : B} {f g : x ⟶ y} (e : f.label = g.label)
    (r : ℂ) (h : r ≠ 0) : f ≅ g where
  hom := ⟨r, fun _ => e⟩
  inv := ⟨r⁻¹, fun _ => e.symm⟩
  hom_inv_id := Cell.ext (mul_inv_cancel₀ h)
  inv_hom_id := Cell.ext (inv_mul_cancel₀ h)

/-- Tensor after switching the two inputs. -/
def swapped (A P : Type*) [AddCommGroup A] [AddCommGroup P] :
    Surface A P × Surface A P ⥤ᵖ Surface A P :=
  let D := Surface A P
  (Gray.pair (snd D D).toPseudofunctor (fst D D).toPseudofunctor).comp (tensor A P)

/-- The braiding component on surfaces `(x,y)` is the zero wire from
`x+y` to `y+x`. It is invertible, with the reverse switch as inverse. -/
def switch (x : B × B) : join x ⟶ join x.swap :=
  ⟨0, add_comm x.1.label x.2.label⟩

theorem switch_switch (x : B × B) : switch x ≫ switch x.swap = 𝟙 (join x) :=
  Wire.ext (zero_add 0)

/-- The interchange square is a genuine pseudonaturality 2-isomorphism. -/
def square {x y : B × B} (f : x ⟶ y) :
    (tensor A P).map f ≫ switch y ≅ switch x ≫ (swapped A P).map f :=
  scale (show f.1.label + f.2.label + 0 = 0 + (f.2.label + f.1.label) by
    rw [add_zero, zero_add, add_comm])
    (χ x.1.label f.2.label) ((χ x.1.label).val_isUnit _).ne_zero

/-- The crossing is pseudonatural with respect to every wire and
every scalar 2-cell, including zero maps between unequal labels. -/
def crossing : Pseudofunctor.StrongTrans (tensor A P) (swapped A P) where
  app := switch
  naturality := square χ
  naturality_naturality {x y} {f g} a := by
    apply Cell.ext
    change a.1.coeff * a.2.coeff * χ x.1.label g.2.label =
      χ x.1.label f.2.label * (a.2.coeff * a.1.coeff)
    by_cases h : a.2.coeff = 0
    · simp [h]
    · rw [a.2.support h, mul_comm a.2.coeff, mul_comm]
  naturality_id x := by
    apply Cell.ext
    change χ x.1.label 0 * (1 * 1 * 1) = 1 * (1 * 1)
    simp
  naturality_comp {x y z} f g := by
    apply Cell.ext
    change χ x.1.label (f.2.label + g.2.label) * (1 * 1 * 1) =
      1 * (1 * (χ y.1.label g.2.label * (1 * (χ x.1.label f.2.label * 1))))
    rw [← f.1.fixed, AddChar.map_add_eq_mul]
    simp [mul_comm]

/-- The scalar in the naturality square of two labelled endomorphisms. -/
def phase (x y : B) (p q : P) : ℂ :=
  ((crossing χ).naturality (a := (x,y)) (b := (x,y)) (loop x p, loop y q)).hom.coeff

@[simp] theorem phase_eq (x y : B) (p q : P) : phase χ x y p q = χ x.label q := rfl

/-- The two sides of crossing one object with a sum of two objects
give the same 2-cell coefficient. -/
theorem hexagon_right (x y z : B) (p q r : P) :
    phase χ x (join (y,z)) p (q + r) = phase χ x y p q * phase χ x z p r :=
  AddChar.map_add_eq_mul _ _ _

/-- The other hexagon is multiplicativity in the component variable. -/
theorem hexagon_left (x y z : B) (p q r : P) :
    phase χ (join (x,y)) z (p + q) r = phase χ x z p r * phase χ y z q r := by
  change χ (x.label + y.label) r = χ x.label r * χ y.label r
  rw [map_add, AddChar.add_apply]

end CatLib.TwoCategory.Pairing
