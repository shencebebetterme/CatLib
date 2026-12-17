/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:36:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SourcePlace
public import CatLib.FusionCategory.Frobenius.LatticeTransfer

/-! # From high braid characters and categorical lifts to the central bounds

The same word lattice provides the simple frames for the expansion
and the fixed arrows available for the comparison of presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open DiagonalObject Contraction FusionCenter Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] FusionCategory.center centerRigid RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    [B : BraidedCategory P.Space] (cup cap : I → ℂˣ)

variable [Fintype (SimpleClass P.Space)] (r : RibbonStructure P.Space)
    (hm : r.IsModular ℂ) {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (F : Center C ⥤ P.Space) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]

def Transfer (δ : ℂ) : Prop :=
  ∀ v ∈ exceptionalPlaces p, ∀ w : AbsoluteValue ℂ ℝ≥0,
    (∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z) →
    IsNonarchimedean w → HasSphericalCompleteness w → Function.Surjective w →
    ∀ (d : FusionTree I × FusionTree I → ℕ) (a : Lattice ℂ P.line d),
      WordLattice r.toBraidingTwist.toPivotal δ (moves P cup cap) w a →
      ∃ x : ∀ X, SumFrame P.line (F.obj X), HasTransfer p F x a w

include hm in
theorem exceptional_of_characters (hp : p.IsSpherical)
    (hd : ∀ (X : Center C) [Simple X], pivotalDimension ℂ r.toBraidingTwist.toPivotal (F.obj X) =
      pivotalDimension ℂ (centerPivotal p) X)
    (ha : BraidExpansion ℂ r (VacuumArrows P cup cap))
    (hc : HighUnitBraidCharacters ℂ P.Space)
    (ht : Transfer P cup cap r p F (∑ i : SimpleClass P.Space, ribbonSimpleDimensionOver ℂ r i ^ 2)) :
    ExceptionalTraceEstimates p := by
  let δ := ∑ i : SimpleClass P.Space, ribbonSimpleDimensionOver ℂ r i ^ 2
  have hδ : δ ≠ 0 := ribbonGlobalDimension_ne_zero_over ℂ r hm
  refine exceptional_of_lattices (L := P.line) (ar := moves P cup cap)
    (q := r.toBraidingTwist.toPivotal) p F hp hδ hd ?_
  intro v hv
  obtain ⟨w,hw,hn,hs,hu,d,a,h⟩ := word_lattice_of_characters P cup cap r hm v δ rfl ha hc
  exact ⟨w,hw,hn,hs,hu,d,a,h,ht v hv w hw hn hs hu d a h⟩

end CatLib.Frobenius.BraidCoordinates
