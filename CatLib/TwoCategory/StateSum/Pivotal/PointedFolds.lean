/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:08:01 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Automatic
public import CatLib.TwoCategory.StateSum.Pivotal.Pointed

/-! # Fold comparisons on the pointed scalar skeleton

The Gray monoid of group degrees satisfies the geometric conditions
before passage to a linear or semisimple completion. The degree group
need not commute. Tensoring reverses the order of the inverse degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Skeleton
open CategoryTheory Pointed.Pentagon
set_option backward.isDefEq.respectTransparency false

variable (G A : Type*) [Group G] [CommGroup A]
local notation "S" => surface G A

/-- Both cuts in a given orientation give the same scalar expression. -/
theorem circular : (S).Circular where
  front_eq _ := rfl
  back_eq _ := rfl

/-- Nested evaluations have the same degree and the identity scalar
compares them, using `(x * y)⁻¹ = y⁻¹ * x⁻¹`. -/
def nested : (S).Nested where
  dual_tensor x y := Vertex.ext (mul_inv_rev x.degree y.degree)
  positive _ _ := cell 1
  negative _ _ := cell 1

/-- Reversing the positive evaluation gives the negative cup. -/
def positiveStar (x : Vertex G A) : ((S).planar.dual ((S).positive x).ev).star ≅ ((S).negative x).coev :=
  cell 1

/-- Reversing the negative evaluation gives the positive cup. -/
def negativeStar (x : Vertex G A) : ((S).planar.dual ((S).negative x).ev).star ≅ ((S).positive x).coev :=
  cell 1

/-- The geometric hypotheses hold together on the scalar skeleton. -/
def pivotalTraceData : (S).PivotalTraceData :=
  ⟨circular G A, ⟨positiveStar G A, negativeStar G A⟩, nested G A⟩

end CatLib.TwoCategory.StateSum.Skeleton
