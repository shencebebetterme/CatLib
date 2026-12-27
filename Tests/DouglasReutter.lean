/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:22:08 +08:00
-/
import CatLib.TwoCategory.StateSum

/-! # Douglas–Reutter, independent client and axiom checks -/

noncomputable section
open CategoryTheory Bicategory CatLib CatLib.TwoCategory Gray
open CatLib.TwoCategory.StateSum CatLib.TwoCategory.StateSum.TenJ
open scoped Classical TensorProduct _root_.DirectSum

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {k : Type*} [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  (lin : TensorLinear k G)

section Cuts
variable {S : Surface G} {d : S.FoldAdjoints} (r : d.SurfaceRibbon)
    (m : S.MateCoherence) {X Y : B} {f : X ⟶ Y}

-- The two sides of 2.2.9 expanded, before imposing any linear structure.
include r m in
example (u : f ⟶ f) :
    (S.planar.dual ((rightTensor G (S.dual Y)).map f ≫ (S.positive Y).ev)).right
      ((rightTensor G (S.dual Y)).map₂ u ▷ (S.positive Y).ev) =
    (S.planar.dual ((S.negative X).coev ≫ (rightTensor G (S.dual X)).map f)).left
      ((S.negative X).coev ◁ (rightTensor G (S.dual X)).map₂ u) :=
  r.trace_eq m u

-- The converse uses neither a simple unit nor characteristic zero.
include lin m in
example [LocallyFiniteSemisimple k B]
    (h : ∀ {U V : B} (p : U ⟶ V) [Simple p], S.back (𝟙 p) = S.backCap (𝟙 p))
    (p : X ⟶ Y) : d.overTwist p = d.underTwist p :=
  (d.surfaceRibbon_iff_simple k lin m).mpr (fun p _ => (h p).symm) p

-- Move from the open twists to equality of all four closures.
include lin m r in
example [CharZero k] [FinitePresemisimple k B] [SimpleObject G.unit]
    (w : S.InvolutiveFolds) (n : S.Nested) (u : f ⟶ f) (a b : Surface.Closure) :
    S.evaluate u a = S.evaluate u b := by
  have h : S.FourClosures := (d.surfaceRibbon_iff_fourClosures k lin m w n
    (FinitePresemisimple.decomposition (k := k)) (FinitePresemisimple.finiteSimples (k := k))).mp r
  exact (S.evaluate_eq h u a).trans (S.evaluate_eq h u b).symm

-- The example computes the open cells using the scalar group law.
example (H A : Type*) [Group H] [CommGroup A] :
    (Skeleton.ribbonTraceData H A).folds.SurfaceRibbon :=
  (Skeleton.ribbonTraceData H A).folds.surfaceRibbon_iff.mpr (Skeleton.ribbon H A)

end Cuts

section Edges

-- Evaluate the discrepancy on the actual ordered boundary of a 5-simplex.
example (w : Finset (Fin 6) → kˣ) :
    Incidence.discrepancy (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex w = 1 :=
  Incidence.discrepancy_eq_one _ w Sphere.linkEuler

-- Replace the skeletal representative in the full edge weight.
variable [CharZero k] [FinitePresemisimple k B] [SimpleObject G.unit]
    {S : Surface G} (c : S.Circular)

include c in
example (x : Edge B) (Y : B) [SimpleObject Y] (e : Bicategory.Equivalence Y x.obj) :
    Edge.weightOf k S lin Y = (S.planar.rightDim k e.hom ^ 2)⁻¹ * x.weight k S lin := by
  rw [Edge.weightOf_equivalence k lin c e, Edge.weightOf_obj]
  rfl

end Edges

section Pentagon
variable [LocallyFiniteSemisimple k B] (s : Simplex G) [Fintype s.ShortLabel]

-- A pure tensor survives changing the planar data between sewing and cutting.
example (P Q : Planar B) (i : s.ShortLabel) (u : (s.with024 i.rep).q0234.Pos)
    (v : (s.with024 i.rep).q0124.Pos) :
    (s.shortSide k Q).symm ((s.with024 i.rep).a0234.map u ≫ (s.with024 i.rep).a0124.map v) =
      DirectSum.lof k _ _ i (u ⊗ₜ[k] v) := by
  rw [← s.shortSide_single k P, s.shortSide_eq P Q, LinearEquiv.symm_apply_apply]

-- Expand three positive face vectors, then sew with an independent choice of bends.
example (P Q : Planar B) (i : s.LongLabel) (a : (s.with13 i).q0123.Pos)
    (b : (s.with13 i).q0134.Pos) (c : (s.with13 i).q1234.Pos) :
    s.shortSide k Q (s.reassociate lin P
      (DirectSum.lof k _ _ i (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) =
        (s.with13 i).a0123.map a ≫ (s.with13 i).a0134.map b ≫ (s.with13 i).a1234.map c := by
  rw [s.reassociate_eq lin P Q, s.shortSide_reassociate, s.longSide_single]

end Pentagon

section Dimension
variable [CharZero k] [FinitePresemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (t : S.PivotalTraceData)
    (A D : B) [Fintype (Edge B)] [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ D))]
    [∀ x : Edge B, Fintype (SimpleClass (A ⟶ x.obj))]

include t

-- Use B.6 with the reciprocal edge weight of Definition 3.3.12.
example (f : A ⟶ D) :
    ∑ x : Edge B, ∑ g : SimpleClass (x.obj ⟶ D), ∑ h : SimpleClass (A ⟶ x.obj),
      (Module.finrank k ((h.rep ≫ g.rep) ⟶ f) : k) * S.dim k lin g.rep *
        S.dim k lin h.rep * x.weight k S lin = S.dim k lin f := by
  simpa only [div_eq_mul_inv, Edge.denominator, Edge.weight] using
    t.factor_dimension k lin f

-- Use B.7 without a simplicity assumption on the boundary strand.
local notation "Paths" => Factor (Edge.obj (B := B)) A D

example (f : A ⟶ D) {ι : Paths → Type*} [∀ p, Fintype (ι p)]
    (b : ∀ p : Paths, Module.Basis (ι p) k (p.composite ⟶ f)) (u : f ⟶ f) :
    let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite f).IsPerfPair :=
      fun p => S.strandPerfect k lin p.composite f
    ∑ p : Paths, Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin) p •
      (u ≫ (S.trace k lin A D).bubble (b p)) = u := by
  have e := congrArg (fun v => u ≫ v) (t.circular.total_factorization k lin f b)
  simpa only [Category.comp_id, Preadditive.comp_sum, Linear.comp_smul] using e

end Dimension

#print axioms Surface.Ribbon.circular_wrinkle
#print axioms Surface.FoldAdjoints.SurfaceRibbon.trace_eq
#print axioms Surface.FoldAdjoints.SurfaceRibbon.circular
#print axioms Surface.FoldAdjoints.surfaceRibbon_iff_trace
#print axioms Surface.FoldAdjoints.surfaceRibbon_iff_simple
#print axioms Surface.FoldAdjoints.surfaceRibbon_iff_fourClosures
#print axioms Skeleton.ribbonTraceData
#print axioms Surface.Circular.dim_equivalence_scale
#print axioms Surface.Circular.pivotal_iff_rightDim_one
#print axioms Surface.backLinear_radical
#print axioms Tetra.backCopairing_eq_copairing
#print axioms Network.mixedValue_eq_sum
#print axioms Geometry.partition_back
#print axioms Geometry.partition_ribbon
#print axioms Surface.Circular.dim_triangle_scale_iso
#print axioms Edge.weightOf_equivalence
#print axioms Tetra.Rebase.copairing_scale
#print axioms Network.frontState_congr_scale
#print axioms Simplex.Rebase.trace_coupon
#print axioms Incidence.discrepancy_eq_one
#print axioms Sphere.linkEuler
#print axioms Edge.cancel_weights
#print axioms Geometry.partition_pivotal
#print axioms Network.Change.action_comp_boundary
#print axioms Network.Change.frontValue
#print axioms Geometry.partition_change
#print axioms Gray.MonoidStructure.mate_interchanger
#print axioms Simplex.shortSide_single
#print axioms Simplex.shortSide_inverse
#print axioms Simplex.reassociate_eq
#print axioms Simplex.reassociate_zPos
#print axioms Simplex.shortSide_zNeg
#print axioms CyclicTrace.cut_transpose
#print axioms Surface.PivotalTraceData.precomposition
#print axioms Surface.PivotalTraceData.incoming
#print axioms Surface.PivotalTraceData.fusion
#print axioms Surface.PivotalTraceData.factor_dimension
#print axioms Surface.PivotalTraceData.total_factorization
#print axioms Surface.Circular.sew_factorization

section SingularPL
open TriangulationB

variable [CharZero k] (h : Gray.IsPrefusion k G)
    {P : G.actions.PlanarPivotal} (S : TensorActions.Pivotal P)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TriangulationB X} {U : TriangulationB Y}
    (hT : T.complex.IsSingularCombinatorialManifold 4)
    (hU : U.complex.IsSingularCombinatorialManifold 4)
    (o : T.Orientation 4) (o' : U.Orientation 4)

-- The cubical and action presentations use the same prefusion proof and dimension.
example : Gray.IsPrefusion k G ↔ G.actions.IsPrefusion k := Iff.rfl
example : Bicategory.dim B k = TwoCategory.dimension k B := rfl

-- Compare the actual edge weights from the open pivotal laws.
example (m : (Surface.ofStrict S).MateCoherence) (r : (Surface.ofStrict S).Ribbon)
    (x : Edge B) :
    letI := h.finite
    letI := h.simple
    (h.simpleDim S ⟨x.obj, x.simple⟩)⁻¹ = x.weight k (Surface.ofStrict S) h.linear := by
  let := h.finite
  let := h.simple
  exact congrArg Inv.inv (h.simpleDim_eq_denominator S
    (h.fourClosures_of_pivotal (Surface.strictPivotalData S m r)) x)

-- Labels and triangulations are allowed to vary at the same time.
example (hS : S.IsSpherical) (e : IsOrientedPLHomeomorphic o o')
    (Ω Ω' : DouglasReutter.Skeleton G.actions) :
    h.stateSumWith S hS hT o Ω = h.stateSumWith S hS hU o' Ω' := by
  rw [← h.stateSum_eq S hS hT o Ω, ← h.stateSum_eq S hS hU o' Ω']
  exact h.stateSum_pl S hS hT hU o o' e

-- The client may supply CatLib's open mate and ribbon laws.
include hT in
example (m : (Surface.ofStrict S).MateCoherence) (r : (Surface.ofStrict S).Ribbon) :
    ∃! z : k, ∀ Ω, DouglasReutter.IsStateSum h S Ω o z :=
  h.existsUnique_stateSum S (Surface.isSpherical_of_mates S h m r) hT o

#print axioms FinitePresemisimple.isSimple_iff
#print axioms Gray.MonoidStructure.isRightDual_iff
#print axioms Surface.isSpherical_of_mates
#print axioms TwoCategory.loopSquaredNorm
#print axioms TwoCategory.homDim_self
#print axioms TwoCategory.componentDim_componentOf

#print axioms Gray.IsPrefusion.dimension_ne_zero
#print axioms Gray.IsPrefusion.trace_eq_backTrace
#print axioms Gray.IsPrefusion.simpleDim_eq_denominator
#print axioms Gray.IsPrefusion.stateSum_dual_basis
#print axioms Gray.IsPrefusion.stateSumWith_bistellar
#print axioms Gray.IsPrefusion.stateSum_pl
#print axioms Gray.IsPrefusion.existsUnique_stateSum
end SingularPL
