/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:08 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Embedding
public import CatLib.TwoCategory.StateSum.Unitary.Gram

/-! # Evaluating the closed state sum with unitary 2-cells

In the scalar case of Douglas–Reutter, Definition 3.3.8
(https://arxiv.org/abs/1812.11933), the two 10j operators at the
distinguished tetrahedron vectors give a scalar and its inverse.
After unitarization this inverse is the categorical adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace StateSum
open Pointed.Pentagon CatLib.TwoCategory.Unitary
open scoped Classical ComplexConjugate
variable {V G : Type*} [Group G]

/-- Evaluate a cell by the unitary isomorphism of complex lines or
the actual dagger of its forward 2-cell according to orientation. -/
def lineWeight (N : Model G Circle) (g : FieldData V G) (c : Cell V) : ℂ :=
  let e := Line.simplex N (g (c.v 0) (c.v 1)) (g (c.v 1) (c.v 2))
    (g (c.v 2) (c.v 3)) (g (c.v 3) (c.v 4))
  if c.pos then Line.read e.val.hom else Line.read (dagger e.val.hom)

/-- The categorical evaluation gives the oriented phase weight. -/
theorem lineWeight_eq (N : Model G Circle) (g : FieldData V G) (c : Cell V) :
    lineWeight N g c = (weight N g c : Circle) := by
  unfold lineWeight weight orient
  dsimp only
  split
  · rfl
  · rw [Circle.coe_inv_eq_conj]
    rfl

theorem lineWeight_opposite (N : Model G Circle) (g : FieldData V G) (c : Cell V) :
    lineWeight N g c.opposite = conj (lineWeight N g c) := by
  rw [lineWeight_eq,lineWeight_eq,← Circle.coe_inv_eq_conj]
  simp [weight,Cell.opposite]

theorem lineWeight_norm (N : Model G Circle) (g : FieldData V G) (c : Cell V) :
    ‖lineWeight N g c‖ = 1 := by
  rw [lineWeight_eq,Circle.norm_coe]

theorem line_product (N : Model G Circle) (g : FieldData V G) (C : Chain V) :
    (C.map (lineWeight N g)).prod = (amplitude N C g : Circle) := by
  induction C with
  | nil => rfl
  | cons c C h =>
    rw [List.map_cons,List.prod_cons,lineWeight_eq,h]
    rfl

variable [Fintype V] [Fintype G]

/-- A complex pentagonator on a finite group can be evaluated on any closed
chain entirely by unitary 2-cells and reflected 2-cells in the C*-bicategory. -/
theorem Z_line (M : Model G ℂˣ) {C : Chain V} (h : Closed C) :
    Z M C = ((Fintype.card G : ℂ) ^ Fintype.card V)⁻¹ *
      ∑ g : Color C G, (C.map (lineWeight (polar M) g.val)).prod := by
  unfold Z
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [closed_phase M h g.property.flat,line_product]
  rfl

end StateSum
end CatLib.TwoCategory
