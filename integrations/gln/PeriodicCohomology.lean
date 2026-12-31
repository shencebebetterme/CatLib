/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:07:26 +08:00
-/
import integrations.gln.OrderedCohomology
import CatLib.FusionCategory.Frobenius.RigidBoundary
import Lean.Util.CollectAxioms

/-! # The pentagon and boundary tests with rigid simple summands

The comparison at a coefficient place follows from cohomological
rigidity on the simple summands. The chosen place and return time
may depend on the finite family under consideration.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Boundary External Hodge Disk.Cuts Growth Growth.Association groupCohomology
set_option backward.isDefEq.respectTransparency false

variable {r n ℓ : ℕ} [Fact ℓ.Prime] {A : Finset ℕ}

theorem prepared_iff (hr : 0 < r) (hn : 0 < n) {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V} :
    Prepared κ τ ↔ τ.IsSemisimpleRepresentation ∧ Transportable κ τ :=
  Association.prepared_iff (Bands.weighted_ordered _ _ hr hn) hr

theorem transportable_pentagon (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl ℓ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V,
      ρ.IsSemisimpleRepresentation → Transportable κ ρ →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h :=
  Association.transportable_pentagon (Bands.weighted_ordered _ _ hr (by decide)) hr κ V

/-- A comparison at any sufficiently large auxiliary prime, simultaneously
for all systems with a finite orbit under the chosen action. -/
theorem periodic_pentagon (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ (D : Pencil.Chart Growth.first (GroupOf r 5)) (f : Growth.FreePair)
        (σ : GroupOf r 5 →ₜ* GroupOf r 5), Testing κ p r 5 D f σ ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
          ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
            π.IsSemisimpleRepresentation → PeriodicAt κ p σ π →
            ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h := by
  obtain ⟨D,test⟩ := Bands.weighted_ordered r 5 hr (by decide)
  refine ⟨max ℓ (Nat.card (Equiv.Perm D.Sheets))+1,fun p hp q => ?_⟩
  obtain ⟨f,_,σ,t⟩ := test ℓ κ p q (by omega) Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨D,f,σ,t,t.periodic_pentagon hr ⟨q,by omega⟩ (by omega)⟩

theorem rigid_pentagon (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      (Set.range π).Finite ∨ (π.IsSemisimpleRepresentation ∧ RigidSummands π) →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h :=
  Association.rigid_pentagon (Bands.weighted_ordered _ _ hr (by decide)) hr V

theorem rigid_fan (hr : 0 < r) (hn : 0 < n)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V}
    (s : τ.IsSemisimpleRepresentation) (h : RigidSummands τ) : FanDetection τ :=
  h.fan s (Bands.weighted_ordered _ _ hr hn) hr

theorem rigid_boundary (hr : 0 < r) (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (s : B.ρ.IsSemisimpleRepresentation) (h : RigidSummands B.ρ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  Association.rigid_boundary (Bands.weighted_ordered _ _ hr (by omega)) hr ok size B s h

theorem adjoint_of_failure (hr : 0 < r) (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible)
    (h : ¬ JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B) :
    (Set.range B.ρ).Infinite ∧ ∃ b : cocycles₁ (Rep.of (B.ρ.linHom B.ρ)), H1π _ b ≠ 0 :=
  Association.adjoint_of_failure (Bands.weighted_ordered _ _ hr (by omega)) hr ok size B irr h

theorem remaining_of_aperiodic (hr : 0 < r)
    (h : ∀ m, 6 ≤ m → m ≤ n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r m) V), τ.IsIrreducible →
          ¬ PeriodicComparison τ → FanDetection τ) : RemainingBoundary n r :=
  Gln.remaining_of_exceptional hr (fun m a b =>
    (exceptional_fans_iff (Bands.weighted_ordered _ m hr (by omega)) hr).mpr (h m a b))

open Lean in
run_cmd do
  for name in [``Gln.prepared_iff, ``Gln.transportable_pentagon, ``Gln.periodic_pentagon,
      ``Gln.rigid_pentagon, ``Gln.rigid_fan, ``Gln.rigid_boundary,
      ``Gln.adjoint_of_failure, ``Gln.remaining_of_aperiodic] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
