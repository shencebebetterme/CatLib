/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:34:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArrowBounds
public import CatLib.FusionCategory.Frobenius.OperationBounds
public import CatLib.FusionCategory.Frobenius.FrameSpecialization

/-! # Simultaneous integral coordinates for the word operations

All the stage, comparison and specialization hypotheses are derived
here. The arithmetic input is the finite contraction bound of §5.3.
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
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter FusionCenter
attribute [local instance] RigidForm.rigid

variable {J : Type} (B : J → BraidedCategory P.Space)
open Reynolds
variable (cup cap : I → kˣ)

variable {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k P.line d)
    (p : PivotalStructure P.Space) (δ : k)

theorem word_frame_bounds (hδ : δ ≠ 0) {w : AbsoluteValue k ℝ≥0} (hw : IsNonarchimedean w)
    (g : ℕ → GroupTuple d k)
    (h : ∀ o, ∀ᶠ n in atTop, (wordTensors P B cup cap base p δ o).Integral w (g n)) :
    FrameBounds P B w p (fun n => base.move (g n)) := by
  let ar := structuralArrows P B cup cap
  have H : ArrowBounds P B cup cap w (fun n => base.move (g n)) :=
    stage_fixed base p δ ar w g h
  exact {
    ops := stage_ops base p δ ar w hw g h
    trace := stage_trace base p δ ar w hw g h
    dual := ⟨δ,hδ,fun x y => (h (.inverse x y)).mono fun n hn =>
      inverse_le base p δ ar w (g n) x y hn⟩
    unit := unit_bounds P B cup cap w _ H
    vacuum := vacuum_bounds P B cup cap w _ H
    assoc := fun a b c => ⟨H (.assoc (leaf a) (leaf b) (leaf c)),
      H (.assocInv (leaf a) (leaf b) (leaf c))⟩
    braid := fun j a b => H (.crossing j (leaf a) (leaf b)) }

section Complex
variable [Finite J] (Q : N.RigidForm ℂ) (D : J → BraidedCategory Q.Space)
    (u v : I → ℂˣ) (a : Lattice ℂ Q.line d) (q : PivotalStructure Q.Space) (z : ℂ)

theorem simultaneous_words (hz : z ≠ 0)
    {w : AbsoluteValue ℂ ℝ≥0} (hw : IsNonarchimedean w)
    {l : ℕ} (hl : l.Prime) (hwl : w l < 1)
    (hc : LocalTensor.ContractionBounds (wordTensors Q D u v a q z) w)
    (Z : Set ℂ) (hZ : Z.Countable) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ x ∈ Z, t x = w x) ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ g : GroupTuple d ℂ, ∀ o, (wordTensors Q D u v a q z o).Integral t g :=
  simultaneous_frames Q D a _ q hw hl hwl hc (word_entries Q D u v a q z)
    (word_frame_bounds Q D u v a q z hz hw) Z hZ

end Complex
end CatLib.Frobenius.BraidCoordinates
