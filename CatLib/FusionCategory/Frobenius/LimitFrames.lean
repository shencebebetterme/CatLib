/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:09:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitStructural
public import CatLib.FusionCategory.Frobenius.PathBound

/-! # From lattice estimates to a single structural limit

For each fixed operation the estimates need only hold eventually.
The normalized vertex frames compare to all stage lattices on every
fixed pair of words. Their recoupling, crossing and vacuum coefficients
specialize together, with no assumed bounds on the vertex gauges.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion RigidForm.rigid

attribute [local instance] line_simple
open Semisimple Filter


open Reynolds UltraLimit Vacuum FusionCenter
variable {J : Type} (B : J → BraidedCategory P.Space)
    {d : FusionTree I × FusionTree I → ℕ} (w : AbsoluteValue k ℝ≥0)
    (base : Lattice k P.line d)

def enumerate (i j l : I) : Vertex d i j l ≃ Active N i j l :=
  Basis.indexEquiv (base (leaf l) (node (leaf i) (leaf j))) (slotBasis N k i j l)

def frameChange (b : Bases N k) : GroupTuple d k :=
  treeChange (k := k) (L := P.line) (d := d) (v := Active N) (labels P).1 base
    (numbering (k := k) (L := P.line) (d := d) (v := Active N) (labels P).1 base (reference P))
    (vertices P b)

structure FrameBounds (p : PivotalStructure P.Space) (l : ℕ → Lattice k P.line d) : Prop where
  ops : StageBounds (fun n => (l n).sizes w)
  trace : TraceBound (k := k) (L := P.line) (d := d) p w l
  dual : ∃ δ : k, δ ≠ 0 ∧ ∀ x y, ∀ᶠ n in atTop,
    basisSize w ((l n x y).tensorProduct (l n y x)) (δ • inversePairing p (l n x y)) ≤ 1
  unit : UnitBounds (k := k) (L := P.line) (v := Active N) N.unit (reference P) (fun n => (l n).sizes w)
  vacuum : VacuumBounds P (fun n => (l n).sizes w)
  assoc : AssocBounds P (fun n => (l n).sizes w)
  braid : ∀ j a b, Bounded (fun n => (l n).sizes w) (node (leaf a) (leaf b))
    (node (leaf b) (leaf a)) (fun _ => ((B j).braiding (P.line a) (P.line b)).hom)

structure FrameLimit (U : Ultrafilter ℕ) (g : ℕ → N.VertexGauge k)
    (u : N.VertexGauge (FieldLimit U w)) : Prop where
  vacuum : ∀ a, Specializes U w (fun i => entry P a (g i)) (entry P a u) ∧
    Specializes U w (fun i => entry P a (g i)⁻¹) (entry P a u⁻¹)
  braid : ∀ j p, Specializes U w (fun i => (data N).act (g i) (BraidCoordinates.braid P.data (B j)) p)
    ((data N).act u (incl U w ∘ BraidCoordinates.braid P.data (B j)) p)
  forward : ∀ a b c d x y, Specializes U w (fun i => (g i • P.data).F a b c d x y)
    ((u • P.data.map (incl U w)).F a b c d x y)
  backward : ∀ a b c d x y, Specializes U w (fun i => (g i • P.data).G a b c d x y)
    ((u • P.data.map (incl U w)).G a b c d x y)

theorem limit_frames [CharZero k] [Finite J] (U : Ultrafilter ℕ)
    (hU : Tendsto id (U : Filter ℕ) atTop) (p : PivotalStructure P.Space)
    (g : ℕ → GroupTuple d k)
    (h : FrameBounds P B w p (fun n => base.move (g n))) :
    ∃ (b : ℕ → Bases N k) (u : N.VertexGauge (FieldLimit U w)),
      (∀ n, Normalized (b n)) ∧ Compared w g (fun n => frameChange P base (b n)) ∧
      FrameLimit P B w U (fun n => gauge (b n)) u := by
  let l := fun n => base.move (g n)
  let e := enumerate P base
  let b := fun n => moving P e (l n)
  have hb : ∀ n, Normalized (b n) := fun n => moving_normalized P e (l n)
  obtain ⟨δ,hδ,hi⟩ := h.dual
  have hv : VertexBounds (k := k) (L := P.line) (v := Active N)
      (fun n => (l n).sizes w) (fun n => vertices P (b n)) := by
    simp only [b,moving_frame]
    exact normalized_bounds (k := k) (L := P.line) (d := d) (v := Active N)
      (labels P) N.unit (reference P) e l p h.unit hδ hi
  have pass {f : ℕ → k} (a : ∃ D, ∀ᶠ n in atTop, w (f n) ≤ D) :
      ∃ D, ∀ᶠ n in U, w (f n) ≤ D := a.imp fun _ h => hU.eventually h
  have hz := vacuum_bound P l b hb h.ops hv h.vacuum
  obtain ⟨u,hu,hb',hf,hg⟩ := limit_structural U w P B (fun n => gauge (b n))
    (fun a => pass (hz a).1) (fun a => pass (hz a).2)
    (fun a t c z x y => pass (forward_bound P l b hb h.ops hv h.assoc a t c z x y))
    (fun a t c z x y => pass (backward_bound P l b hb h.ops hv h.assoc a t c z x y))
    (fun j z => pass (braid_bound P l b hb h.ops hv (B j) (h.braid j) z))
  refine ⟨b,u,hb,?_,hu,hb',hf,hg⟩
  simp only [frameChange,b,moving_frame]
  exact compare_normalized (k := k) (L := P.line) (d := d) (v := Active N)
      (labels P) N.unit (reference P) e base p g h.ops h.trace h.unit hδ hi

end CatLib.Frobenius.BraidCoordinates
