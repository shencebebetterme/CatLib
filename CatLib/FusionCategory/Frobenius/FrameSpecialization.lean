/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:14:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StructuralEntry
public import CatLib.FusionCategory.Frobenius.TensorStages

/-! # Specialization of all structural operations in the same frames

Each matrix entry uses finitely many auxiliary scalars. A single
isomorphism with the limit field can agree with the inclusion on
all these scalars and all the original operation matrices at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    (B : J → BraidedCategory P.Space)
    {S : Type} [Countable S] [Finite J]
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice ℂ P.line d)
    (A : S → LocalTensor d ℂ)

def StructuralFamily := ∀ s i j,
  Structural P B (fun b => (A s).block (frameChange P base b) i j)

theorem specialize_family
    (ha : StructuralFamily P B base A)
    {U : Ultrafilter ℕ} {w : AbsoluteValue ℂ ℝ≥0}
    {b : ℕ → Bases N ℂ} (hb : ∀ n, Normalized (b n))
    {u : N.VertexGauge (FieldLimit U w)}
    (h : FrameLimit P B w U (fun n => gauge (b n)) u) :
    ∃ T : GroupTuple d (FieldLimit U w), ∀ s, MatrixLimit U w
      (fun n => (A s).block (frameChange P base (b n))) (((A s).map (incl U w)).block T) := by
  let D := Σ s, (A s).Rows × (A s).Cols
  choose Z hZ hspec using fun t : D => (ha t.1 t.2.1 t.2.2).specialize
  have hz := (constants_finite P B).countable.union
    (Set.countable_iUnion fun t : D => (hZ t).countable)
  obtain ⟨e,he,hA⟩ := LocalTensor.fix_coefficients A U w _ hz
  obtain ⟨b',hb',hl⟩ := realize_limit P B e (fun x hx => he x (.inl hx)) h
  refine ⟨mapGroup e.toRingHom (frameChange P base b'),fun s i j => ?_⟩
  have hs : ∀ x ∈ Z ⟨s,i,j⟩, e x = incl U w x :=
    fun x hx => he x (.inr (Set.mem_iUnion.mpr ⟨⟨s,i,j⟩,hx⟩))
  have heq := (A s).block_map e.toRingHom (frameChange P base b') i j
  have hm : ∀ (X Y : LocalTensor d (FieldLimit U w)), X = Y → HEq X.block Y.block :=
    fun _ _ h => h ▸ HEq.rfl
  rw [eq_of_heq (hm ((A s).map e.toRingHom) ((A s).map (incl U w)) (hA s))] at heq
  rw [← heq]
  exact hspec ⟨s,i,j⟩ e hs b b' hb hb' hl

/-- A countable integral model from finite contraction tests and
structural word formulas, without a separate convergence hypothesis. -/
theorem simultaneous_frames (p : PivotalStructure P.Space)
    {v : AbsoluteValue ℂ ℝ≥0} (hv : IsNonarchimedean v)
    {l : ℕ} (hl : l.Prime) (hvl : v l < 1)
    (hc : LocalTensor.ContractionBounds A v) (ha : StructuralFamily P B base A)
    (hs : ∀ g : ℕ → GroupTuple d ℂ, (∀ s, ∀ᶠ n in atTop, (A s).Integral v (g n)) →
      FrameBounds P B v p (fun n => base.move (g n)))
    (Z : Set ℂ) (hz : Z.Countable) :
    ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ z ∈ Z, w z = v z) ∧
      IsNonarchimedean w ∧ HasSphericalCompleteness w ∧ Function.Surjective w ∧
      ∃ g : GroupTuple d ℂ, ∀ s, (A s).Integral w g := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : Tendsto id (U : Filter ℕ) atTop := by
    rw [Tendsto,Filter.map_id]
    exact Ultrafilter.of_le _
  refine LocalTensor.simultaneous A hv hl hvl hc Z hz U hU ?_
  intro g hg
  obtain ⟨b,u,hb,hc',hu⟩ := limit_frames P B v base U hU p g (hs g hg)
  obtain ⟨T,hT⟩ := specialize_family P B base A ha hb hu
  exact ⟨fun n => frameChange P base (b n),T,
    fun i a c => (hc'.1 i a c).imp fun _ h => hU.eventually h,
    fun i a c => (hc'.2 i a c).imp fun _ h => hU.eventually h,hT⟩

end CatLib.Frobenius.BraidCoordinates
