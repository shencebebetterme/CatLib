/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:05:55 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Surface
public import CatLib.TwoCategory.Pointed.Pentagon.Tensor

/-! # The spherical closures of the pointed scalar skeleton

The untwisted Gray monoid of invertible degrees has arbitrary scalar
coupons and the inverse degree supplies the dual. This example concerns
the actual scalar 2-groupoid before any linear or semisimple completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Skeleton
open CategoryTheory Bicategory Pointed.Pentagon
set_option backward.isDefEq.respectTransparency false

variable {G A : Type*} [CommGroup A] {x y : Vertex G A}
local macro "units_only " R:term : tactic => `(tactic|
  (apply Eq.trans (b := (1 : $R))
   · repeat' first | rfl | exact inv_one | apply mul_unit
   · symm
     repeat' first | rfl | exact inv_one | apply mul_unit))

/-- Both bends between reverse arrows have scalar `1`. -/
def adj (f : x ⟶ y) (g : y ⟶ x) : Bicategory.Adjunction f g where
  unit := (1 : A)
  counit := (1 : A)
  left_triangle := by units_only A
  right_triangle := by units_only A

/-- Reverse the equality of degrees and use the unit scalar bends. -/
def strand (f : x ⟶ y) : Ambi f :=
  ⟨⟨f.eq.symm⟩, adj _ _, adj _ _⟩

/-- Rotating a coupon preserves its scalar. -/
theorem mate {f g : x ⟶ y} (u : f ⟶ g) :
    (Bicategory.conjugateEquiv (strand g).out (strand f).out u : A) = u := by
  rw [Bicategory.conjugateEquiv_apply']
  change (1 : A)⁻¹ * (1 * ((u : A) * (1⁻¹ * (1 * 1)))) = _
  simp

variable (G A)

/-- The common adjoints and the equality of mates on the scalar skeleton. -/
def planar : Planar (Vertex G A) where
  dual := strand
  rotation {x y f g} u := by
    rw [mate, Bicategory.conjugateEquiv_apply']
    change (1 : A)⁻¹ * (1 * ((u : A) * (1⁻¹ * (1 * 1)))) = _
    simp

/-- The comparison for pasting is the scalar `1` on the unique reverse strand. -/
def compatible : Compatible (planar G A) where
  flip _ := ⟨cell 1, by units_only A, by units_only A, by units_only A, by units_only A⟩
  identity _ := ⟨cell 1, by units_only A, by units_only A, by units_only A, by units_only A⟩
  comp _ _ := ⟨cell 1, by units_only A, by units_only A, by units_only A, by units_only A⟩

variable [Group G]

/-- Object duality uses `x⁻¹`. Tensor translation preserves the bends. -/
def surface : Surface (gray G A) where
  planar := planar G A
  compatible := compatible G A
  left _ := fun {_ _} _ => ⟨cell 1, by units_only A, by units_only A, by units_only A, by units_only A⟩
  right _ := fun {_ _} _ => ⟨cell 1, by units_only A, by units_only A, by units_only A, by units_only A⟩
  dual x := ⟨x.degree⁻¹⟩
  positive x := (gray G A).dualOfInverse (Vertex.ext (mul_inv_cancel _))
    (Vertex.ext (inv_mul_cancel _))
  negative x := (gray G A).dualOfInverse (Vertex.ext (inv_mul_cancel _))
    (Vertex.ext (mul_inv_cancel _))

variable {G A}

@[simp] theorem front {f : x ⟶ y} (u : f ⟶ f) :
    ((surface G A).front u : A) = u := by
  change (1 : A) * (1 * (u : A) * 1) = _
  simp

@[simp] theorem back {f : x ⟶ y} (u : f ⟶ f) :
    ((surface G A).back u : A) = u := by
  change (1 : A) * ((u : A) * 1 * 1) = _
  simp

/-- The two spherical closures agree on every scalar coupon. -/
theorem spherical (G A : Type*) [Group G] [CommGroup A] : (surface G A).Spherical :=
  fun _ u => (front u).trans (back u).symm

end CatLib.TwoCategory.StateSum.Skeleton
