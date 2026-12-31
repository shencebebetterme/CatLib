/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:28:15 +08:00
-/
import integrations.gln.UniformCohomology
import CatLib.FusionCategory.Frobenius.MixedSections
import CatLib.FusionCategory.Frobenius.AbelianPentagon
import CatLib.FusionCategory.Frobenius.InterpolatedFans
import Lean.Util.CollectAxioms

/-! # Joint sections for mixed systems and detection on the boundary

The virtually abelian factor may have infinite image. The sections also
work on direct summands and in arbitrary length.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Hodge Growth Growth.Association Growth.Torus
open External Boundary Disk.Cuts
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 880000

variable {r n : ℕ} {S : Finset ℕ} {V W : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}

theorem abelian_boundary (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (T : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ T]
    (s : T.ρ.IsSemisimpleRepresentation) (h : VirtuallyAbelian T.ρ) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) T :=
  h.boundary ((uniform_ordered r hr).at_length (by omega)) hr ok size T s

theorem abelian_pentagon (hr : 0 < r) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃ F : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      π.IsSemisimpleRepresentation → VirtuallyAbelian π →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests F π Five.chart h :=
  VirtuallyAbelian.pentagon (uniform_ordered r hr) hr V

theorem mixed_fan (hr : 0 < r) (hn : 0 < n)
    (s : A.IsSemisimpleRepresentation) (l : RecurrentPlaces A)
    (t : B.IsSemisimpleRepresentation) (h : VirtuallyAbelian B) : FanDetection (A.tprod B) :=
  Torus.mixed_fan (uniform_ordered r hr) hr hn s l t h

theorem interpolable_fan (hr : 0 < r) (hn : 0 < n) (h : Interpolable A) : FanDetection A :=
  h.fan (uniform_ordered r hr) hr hn

theorem interpolable_boundary (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (T : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ T]
    (irr : T.ρ.IsIrreducible) (h : ∀ τ : Representation ℂ (Ordered r S.card) T,
      τ.comp (Delete.active r ok) = T.ρ → Interpolable τ) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) T :=
  joint_of_active_fans ok size T irr (fun τ e => interpolable_fan hr (by omega) (h τ e))

theorem interpolable_at_place {ℓ : ℕ} [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (hr : 0 < r) :
    ∃ μ, ∀ (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r n) V), InterpolableAt κ τ → Chambers μ τ :=
  Torus.uniform_at κ (uniform_ordered r hr) hr

theorem mixed_sections :
    ∃ μ : SectionFamily, (∀ r, 0 < r → AllSystems (μ r)) ∧ DiagonalChambers μ :=
  Torus.mixed_sections uniform_ordered

open Lean in
run_cmd do
  for name in [``Gln.abelian_boundary, ``Gln.abelian_pentagon, ``Gln.mixed_fan,
      ``Gln.interpolable_fan, ``Gln.interpolable_boundary, ``Gln.interpolable_at_place,
      ``Gln.mixed_sections] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
