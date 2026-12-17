/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:02:43 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.PointedFolds
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical

/-! # Open ribbon and bent triangles on group degrees

Evaluate the open comparisons for the pointed scalar skeleton directly.
All canonical 2-cells in the cusp, cup, cap and interchanger have scalar
`1`, for arbitrary group degrees and abelian scalar group.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Skeleton
open CategoryTheory Bicategory Pointed.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (G A : Type*) [Group G] [CommGroup A]
local notation "S" => surface G A
local macro "units_only " R:term : tactic => `(tactic|
  (refine Eq.trans (b := (1 : $R)) ?_ (Eq.symm ?_)
   all_goals
     repeat' first | rfl | exact inv_one | apply mul_unit
   all_goals
     simp only [eqToIso.inv, eqToIso.hom, eqToHom_app]
     rfl))

/-- The two unitor equations and the three-strand associativity
equation reduce to products of identity scalars. -/
theorem mateCoherence : (S).MateCoherence where
  left f := by units_only A
  right f := by units_only A
  assoc f g h := by units_only A

/-- The bent zigzags follow by transporting the ordinary adjunctions. -/
theorem bentTriangles : (S).BentTriangles := (mateCoherence G A).triangles

/-- The two twists agree before closing the diagram. -/
theorem ribbon : (S).Ribbon := by
  intro x y f
  unfold Ambi.Ribbon
  units_only A

/-- Double inversion returns the original degree and the opposite
evaluation is the original one after transport. -/
def involutiveFolds : (S).InvolutiveFolds where
  twice x := Vertex.ext (inv_inv x.degree)
  evaluation _ := cell 1

/-- Apply Proposition 2.2.9 to the open data of the scalar skeleton. -/
theorem circular_of_ribbon : (S).Circular :=
  Surface.Ribbon.circular (ribbon G A) (bentTriangles G A)
    ⟨positiveStar G A, negativeStar G A⟩ (involutiveFolds G A)

/-- Only the positive tensor and adjoint laws are needed on group degrees. -/
def pivotalData : (S).PivotalData where
  involutive := involutiveFolds G A
  nested := (nested G A).toPositiveNested
  adjoint := positiveStar G A
  mates := mateCoherence G A
  ribbon := ribbon G A

/-- The pivotal trace data obtained by bending the scalar strands. -/
def ribbonTraceData : (S).PivotalTraceData :=
  (pivotalData G A).traceData

end CatLib.TwoCategory.StateSum.Skeleton
