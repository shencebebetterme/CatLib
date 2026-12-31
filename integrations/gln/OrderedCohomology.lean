/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:29:08 +08:00
-/
import integrations.gln.OrderedWeights
import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection
import Lean.Util.CollectAxioms

/-! # Uniform four-point forms and boundary detection beyond the diagonal

These statements are independent applications of the ordered weights.
They are not assumptions of `Gln.theorem11`.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Boundary External Hodge Disk.Cuts Growth Growth.Association
set_option backward.isDefEq.respectTransparency false

variable {r n ℓ : ℕ} [Fact ℓ.Prime] {A : Finset ℕ}

theorem prepared_pentagon (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl ℓ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V, Prepared κ ρ →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h :=
  Association.prepared_pentagon (Bands.weighted_ordered _ _ hr (by decide)) hr κ V

/-- The four-point forms are chosen before the five-point representation. -/
theorem finite_pentagon (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V, (Set.range ρ).Finite →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h :=
  Association.finite_pentagon (Bands.weighted_ordered _ _ hr (by decide)) hr V

theorem prepared_fan (hr : 0 < r) (hn : 0 < n) {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V} (h : Prepared κ τ) :
    FanDetection τ :=
  h.fan (Bands.weighted_ordered _ _ hr hn) hr

theorem finite_fan (hr : 0 < r) (hn : 0 < n)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V} (h : (Set.range τ).Finite) :
    FanDetection τ :=
  Association.finite_fan (Bands.weighted_ordered _ _ hr hn) hr h

/-- Boundary injectivity for every active set and every finite linear
image, with no bound on rank and no restriction on the cocycle. -/
theorem finite_boundary (hr : 0 < r) (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (h : (Set.range B.ρ).Finite) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  Association.finite_boundary (Bands.weighted_ordered _ _ hr (by omega)) hr ok size B h

theorem ordered_boundary_of_exceptional (hr : 0 < r)
    (h : ∀ m, 5 ≤ m → m ≤ n → ExceptionalFans m r) :
    OrderedBoundaryAt n r :=
  Association.ordered_boundary_of_exceptional
    (fun m _ _ => Bands.weighted_ordered r m hr (by omega)) hr h

theorem remaining_of_exceptional (hr : 0 < r)
    (h : ∀ m, 6 ≤ m → m ≤ n → ExceptionalFans m r) :
    RemainingBoundary n r :=
  Association.remaining_of_exceptional
    (fun m _ _ => Bands.weighted_ordered r m hr (by omega)) hr h

open Lean in
run_cmd do
  for name in [``Gln.prepared_pentagon, ``Gln.finite_pentagon, ``Gln.prepared_fan,
      ``Gln.finite_fan, ``Gln.finite_boundary, ``Gln.ordered_boundary_of_exceptional,
      ``Gln.remaining_of_exceptional] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
