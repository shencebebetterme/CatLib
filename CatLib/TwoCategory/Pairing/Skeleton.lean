/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:47:44 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Basic.Complex.Basic

/-! # A two-level pointed skeleton

Components have labels in `A` and simple loops in each component have
labels in `P`. Distinct components have no 1-cells between them. Two
different loop labels admit only the zero 2-cell. This models the
pointed labels before taking sums or splitting condensations. In
particular this skeleton itself is not claimed to be a fusion 2-category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory
open scoped Bicategory

universe u v

/-- A surface label. The parameter `P` specifies the group of loop labels. -/
@[ext] structure Surface (A : Type u) (P : Type v) where
  label : A

variable {A : Type u} {P : Type v} {x y z : Surface A P}

/-- A wire has a particle label and stays in its component. -/
@[ext] structure Wire (x y : Surface A P) where
  label : P
  fixed : x.label = y.label

/-- A scalar 2-cell has zero coefficient unless its endpoints have equal labels. -/
@[ext] structure Cell (f g : Wire x y) where
  coeff : ℂ
  support : coeff ≠ 0 → f.label = g.label

instance wireCategory (x y : Surface A P) : Category (Wire x y) where
  Hom := Cell
  id _ := ⟨1, fun _ => rfl⟩
  comp a b := ⟨a.coeff * b.coeff, fun h =>
    (a.support (left_ne_zero_of_mul h)).trans (b.support (right_ne_zero_of_mul h))⟩
  id_comp _ := Cell.ext (one_mul _)
  comp_id _ := Cell.ext (mul_one _)
  assoc _ _ _ := Cell.ext (mul_assoc ..)

variable {f g h : Wire x y}

@[simp] theorem coeff_id (f : Wire x y) : Cell.coeff (𝟙 f) = 1 := rfl
@[simp] theorem coeff_comp (a : f ⟶ g) (b : g ⟶ h) :
    Cell.coeff (a ≫ b) = a.coeff * b.coeff := rfl

/-- Change a label along equality, with coefficient one. -/
def identify (e : f.label = g.label) : f ≅ g where
  hom := ⟨1, fun _ => e⟩
  inv := ⟨1, fun _ => e.symm⟩
  hom_inv_id := Cell.ext (one_mul _)
  inv_hom_id := Cell.ext (one_mul _)

theorem identify_eqToIso (e : f.label = g.label) :
    identify e = eqToIso (Wire.ext e) := by
  have h : f = g := Wire.ext e
  subst g
  rfl

/-- Distinct particle labels cannot become isomorphic by rescaling. -/
theorem iso_iff_label (f g : Wire x y) : Nonempty (f ≅ g) ↔ f.label = g.label := by
  refine ⟨fun ⟨e⟩ => e.hom.support ?_, fun h => ⟨identify h⟩⟩
  intro h
  have w := congrArg Cell.coeff e.hom_inv_id
  change e.hom.coeff * e.inv.coeff = 1 at w
  rw [h, zero_mul] at w
  exact zero_ne_one w

variable [AddCommGroup P]

instance quiver : Quiver (Surface A P) where
  Hom := Wire

/-- The identity particle is zero and composition adds particle labels. -/
instance surfaceCategoryStruct : CategoryStruct (Surface A P) where
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.label + g.label, f.fixed.trans g.fixed⟩

/-- A loop of label `p` at `x`. -/
def loop (x : Surface A P) (p : P) : x ⟶ x := ⟨p, rfl⟩

/-- Whiskering transports the scalar without changing it. -/
def left (f : x ⟶ y) {g h : y ⟶ z} (a : Cell g h) : Cell (f ≫ g) (f ≫ h) :=
  ⟨a.coeff, fun ha => congrArg (f.label + ·) (a.support ha)⟩

/-- Right whiskering adds the same label on the right. -/
def right {f g : x ⟶ y} (a : Cell f g) (h : y ⟶ z) : Cell (f ≫ h) (g ≫ h) :=
  ⟨a.coeff, fun ha => congrArg (· + h.label) (a.support ha)⟩

/-- The strict bicategory with additive 1-composition and multiplicative
2-composition. Interchange is commutativity of the scalar product. -/
instance bicategory : Bicategory (Surface A P) where
  homCategory X Y := wireCategory X Y
  whiskerLeft := left
  whiskerRight := right
  associator f g h := identify (add_assoc f.label g.label h.label)
  leftUnitor f := identify (zero_add f.label)
  rightUnitor f := identify (add_zero f.label)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft a := Cell.ext (show a.coeff = 1 * (a.coeff * 1) by simp)
  comp_whiskerLeft _ _ _ _ a := Cell.ext (show a.coeff = 1 * (a.coeff * 1) by simp)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id a := Cell.ext (show a.coeff = 1 * (a.coeff * 1) by simp)
  whiskerRight_comp a _ _ := Cell.ext (show a.coeff = 1 * (a.coeff * 1) by simp)
  whisker_assoc _ _ _ a _ := Cell.ext (show a.coeff = 1 * (a.coeff * 1) by simp)
  whisker_exchange a b := Cell.ext (mul_comm b.coeff a.coeff)
  pentagon _ _ _ _ := Cell.ext (show (1 : ℂ) * (1 * 1) = 1 * 1 by simp)
  triangle _ _ := Cell.ext (one_mul _)

instance strict : Bicategory.Strict (Surface A P) where
  id_comp f := Wire.ext (zero_add f.label)
  comp_id f := Wire.ext (add_zero f.label)
  assoc f g h := Wire.ext (add_assoc f.label g.label h.label)
  leftUnitor_eqToIso _ := identify_eqToIso _
  rightUnitor_eqToIso _ := identify_eqToIso _
  associator_eqToIso _ _ _ := identify_eqToIso _

/-- Two objects are linked by a wire exactly when their labels agree. -/
theorem wire_iff_label (x y : Surface A P) : Nonempty (x ⟶ y) ↔ x.label = y.label :=
  ⟨fun ⟨f⟩ => f.fixed, fun h => ⟨⟨0,h⟩⟩⟩

end CatLib.TwoCategory.Pairing
