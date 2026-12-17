/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:20:48 +08:00
-/
import papers.P20261213_Chen_PivotalFusion2Categories.Main
import CatLib.TwoCategory.StateSum.Pivotal.PointedRibbon
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite

/-! Standalone applications of the pivotal 2-category results. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.TwoCategory.StateSum

namespace PivotalFusionTwoCategoriesTests

section Surface
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : Gray.MonoidStructure B}
  {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] {S : Surface G}

-- Finiteness and multiplicativity already imply torsion in every characteristic.
omit [CharZero k] in
example (h : Gray.IsPrefusion k G) (p : S.PivotalData) (X : B) [SimpleObject X] :
    letI := h.finite.toLocallyFiniteSemisimple
    letI := h.simple
    IsOfFinOrder (S.ratio k h.linear X) := by
  let := h.finite.toLocallyFiniteSemisimple
  let := h.simple
  exact p.traceData.ratio_isOfFinOrder k h.linear h.finite.decomposition
    h.finite.finiteSimples X

-- Choose right duals only. The negative pair, the opposite comparisons
-- and both cut identities are constructed by the library.
example (h : Gray.IsPrefusion k G) (d : Surface.RightDuals G)
    (n : d.surface.PositiveNested) (a : d.AdjointFolds)
    (m : d.surface.MateCoherence) (r : d.surface.Ribbon) :
    d.surface.Spherical :=
  Chen.theorem_B (d.pivotalData n a m r) k h

-- Start instead with the two actual open twists of Proposition 2.2.9.
example (h : Gray.IsPrefusion k G) (d : S.FoldAdjoints) (r : d.SurfaceRibbon)
    (m : S.MateCoherence) (w : S.InvolutiveFolds) (n : S.PositiveNested)
    {X Y : B} {u : X ⟶ Y} (a : u ⟶ u) : S.backCap a = S.frontCap a :=
  Chen.theorem_B_trace ⟨w, n, d.positive, m, d.surfaceRibbon_iff.mp r⟩ k h a

-- Only the back cuts on simple identity coupons need to be tested.
example (h : Gray.IsPrefusion k G) (d : S.FoldAdjoints)
    (m : S.MateCoherence) (w : S.InvolutiveFolds) (n : S.PositiveNested)
    (test : ∀ {X Y : B} (f : X ⟶ Y) [Simple f], S.backCap (𝟙 f) = S.back (𝟙 f)) :
    S.FourClosures :=
  (h.fourClosures_iff_simple_back m w n d.positive).mpr test

-- Existing clients of the fusion API can forget completeness.
example (h : Gray.IsFusion k G) (t : S.PivotalTraceData) : S.Spherical :=
  h.spherical t

-- All four evaluations, including the source cups, agree.
example (h : Gray.IsPrefusion k G) (t : S.PivotalTraceData) : S.FourClosures :=
  h.fourClosures t
end Surface

section Bimodules
variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]

example {P : Planar (BimCat ℂ C)} (c : Compatible P) : PivotalStructure C :=
  BimCat.pivot ℂ C c

-- Use the actual relative tensor and regular bimodule, with no Gray model.
example {P : Planar (Bimodules ℂ C)} (c : Compatible P) : AdmitsPivotalStructure C :=
  Chen.theorem_A_1 C c

example (p : LoopPivotal (Bimodules.tensor ℂ C) (Bimodules.unit ℂ C)) :
    (Bimodules.pivot ℂ C p.compatible).IsTraceSpherical :=
  Bimodules.pivot_trace_spherical ℂ C p

example (p : LoopPivotal (Bimodules.tensor ℂ C) (Bimodules.unit ℂ C)) :
    AdmitsSphericalStructure C :=
  Chen.theorem_A_2 C p

example (h : ¬ AdmitsSphericalStructure C) :
    IsEmpty (LoopPivotal (Bimodules.tensor ℂ C) (Bimodules.unit ℂ C)) :=
  Chen.theorem_A_2_obstruction C h

-- Construct the required open data from the usual mate and ribbon equations.
open Bicategory Bicategory.Prod in
example (P : Planar (Bimodules ℂ C)) (c : Compatible P)
    (right : ∀ D, Preserves P ((sectL _ D).toPseudofunctor.comp (Bimodules.tensor ℂ C)))
    (left : ∀ X, Preserves P ((sectR X _).toPseudofunctor.comp (Bimodules.tensor ℂ C)))
    (d : ∀ X, LoopDual (Bimodules.tensor ℂ C) (Bimodules.unit ℂ C) X)
    (m : ∀ X, (d X).MateCoherence) (r : ∀ X, (d X).Ribbon P) :
    AdmitsSphericalStructure C :=
  Chen.theorem_A_2 C (LoopPivotal.ofCoherent P c right left d m r)

-- A.2 without a simple-unit or trace hypothesis.
example {G : Gray.MonoidStructure (BimCat ℂ C)} (lin : Gray.TensorLinear ℂ G)
    (d : Surface.RightDuals G) (n : d.surface.PositiveNested) (a : d.AdjointFolds)
    (m : d.surface.MateCoherence) (r : d.surface.Ribbon) : AdmitsSphericalStructure C :=
  Chen.theorem_A_pivotal C lin (d.pivotalData n a m r)

example {G : Gray.MonoidStructure (BimCat ℂ C)} [SimpleObject G.unit]
    (lin : Gray.TensorLinear ℂ G) {S : Surface G} (c : S.Circular) :
    (BimCat.pivot ℂ C S.compatible).IsTraceSpherical :=
  BimCat.pivot_trace_spherical ℂ C lin c

example (h : ¬ AdmitsPivotalStructure C) (P : Planar (BimCat ℂ C)) : IsEmpty (Compatible P) :=
  ⟨fun c => h (Chen.theorem_A_planar C c)⟩
end Bimodules

-- The noncommutative degree group checks reversal of the two tensor factors.
example : (Skeleton.surface (Equiv.Perm (Fin 3)) (ZMod 5)ˣ).PivotalData :=
  Skeleton.pivotalData _ _

end PivotalFusionTwoCategoriesTests

#print axioms LoopDual.natural_right
#print axioms LoopDual.MateCoherence.left_zigzag
#print axioms LoopPivotal.ofCoherent
#print axioms LoopDual.pair
#print axioms LoopDual.loopTurn
#print axioms LoopTurn.restrict_spherical_of_split
#print axioms Bimodules.pivot_trace_spherical_at_free
#print axioms Bimodules.pivot_trace_spherical
#print axioms Chen.theorem_A_1
#print axioms Chen.theorem_A_2
#print axioms Chen.theorem_A_2_obstruction
#print axioms Chen.theorem_A_planar
#print axioms Chen.theorem_A_weak
#print axioms Chen.theorem_A_pivotal
#print axioms Chen.theorem_A_presentation
#print axioms Chen.theorem_A_obstruction
#print axioms Chen.no_pivotal_of_no_spherical
#print axioms Chen.theorem_A_of_charge
#print axioms Chen.equation_1
#print axioms Chen.lemma_2_1
#print axioms Chen.corollary_3_1
#print axioms Chen.center_related_vec
#print axioms Chen.obstructions_of_unique_charge
#print axioms Chen.ratio_linked
#print axioms Chen.lemma_4_1
#print axioms Chen.proposition_4_2
#print axioms Chen.lemma_4_3
#print axioms Chen.ratio_tensor
#print axioms Chen.theorem_B
#print axioms Chen.theorem_B_trace
#print axioms Chen.theorem_B_scalar
#print axioms Surface.RightDuals.pivotalData
#print axioms Surface.PositiveNested.toNested
#print axioms Surface.InvolutiveFolds.foldAdjoints
#print axioms Surface.PivotalData.traceData
#print axioms isOfFinOrder_of_mul_mem_finite
#print axioms Surface.PivotalTraceData.ratio_isOfFinOrder
#print axioms Gray.IsPrefusion.fourClosures_iff_simple_back
#print axioms Surface.PivotalTraceData.fourClosures
#print axioms Skeleton.pivotalData
#print axioms Skeleton.pivotalTraceData
#print axioms ModCat.center_completion_obstruction
#print axioms DeloopingSurface.fourClosures_iff
#print axioms FusionCenter.no_pivot_of_unique_center_ribbon
