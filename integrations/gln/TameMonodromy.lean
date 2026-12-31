/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:53:44 +08:00
-/
import integrations.gln.LiftedMonodromy
import integrations.gln.OpenLifting

/-! # Surjective monodromy onto the special fiber group -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
open scoped Classical

open Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] {k K G : Type} [Field k] [Field K] [Group G]
    [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] [Algebra k K] [IsAlgClosed k]
    [Algebra (WittVector p k) ℂ] [Algebra (FractionRing (WittVector p k)) ℂ]
    [IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) ℂ]
    [IsAlgClosure (FractionRing (WittVector p k)) ℂ]
    {I J : Type} [Finite I] [Nonempty I] [Fintype J] {f : I → (WittVector p K)ˣ}
    {U : I → Subring K} {V : I → I → Subring K} {Z : I → J → (WittVector p K)ˣ}
    {φ : G →* RingAut K} {F : Frames p constantCoeff f U V Z}

private theorem from_open {S D : Subring (WittVector p K)}
    [Algebra (WittVector p k) D] [Algebra.Smooth (WittVector p k) D]
    [LocallyPathConnectedSpace (Point (WittVector p k) D)]
    {ρ : G →* RingAut (WittVector p K)} (L : OpenLift m ρ D S)
    (t : (m:K) ≠ 0)
    (b : ∀ a, (algebraMap (WittVector p k) D a).val = embed p k K a)
    (x : Point (WittVector p k) D) :
    ∃ s : (FundamentalGroup (Point (WittVector p k) D) x)ᵐᵒᵖ →* L.group,
      Surjective s := by
  let _ := ((Subring.inclusion L.le).comp (algebraMap (WittVector p k) D)).toAlgebra
  obtain ⟨_,act,sur,_⟩ := monodromy L t b (fun _ => rfl) x
  exact ⟨act,sur⟩

private theorem transport {A B R G : Type} [Group A] [Group B] [CommRing R] [Group G]
    {ρ : G →* RingAut R} {S : Subring R} {a b : Stable ρ S}
    (act : A →* a.action.range) (sur : Surjective act) (α : b.action.range ≃* B) :
    ∃ s : A →* B, Surjective s :=
  ⟨α.toMonoidHom.comp act,α.surjective.comp sur⟩

/-- Lift sections, identify the invariant chart rings, and apply Riemann
existence. Every deck transformation on the chosen chart occurs as the
monodromy of a loop on the complex open. -/
theorem special
    (M : Symmetries m F (Witt.lift p φ) φ) (free : M.Free)
    (C : Cover k (weights constantCoeff f) U V)
    (base : FixedBase k F.atlas (embed p k K) (invariants (Witt.lift p φ)))
    (h : OpenRoots m (embed p k K) f Z)
    (fin : ∀ i, Finite (M.stable i).action.range)
    [Algebra (WittVector p k) (openBase (embed p k K) f)]
    (b : ∀ a, (algebraMap (WittVector p k) (openBase (embed p k K) f) a).val = embed p k K a)
    [Algebra.Smooth (WittVector p k) (openBase (embed p k K) f)]
    [LocallyPathConnectedSpace (Point (WittVector p k) (openBase (embed p k K) f))]
    (x : Point (WittVector p k) (openBase (embed p k K) f)) (i : I) :
    ∃ s : (FundamentalGroup (Point (WittVector p k) (openBase (embed p k K) f)) x)ᵐᵒᵖ →*
      (M.stable i).action.range, Surjective s := by
  obtain ⟨L,e⟩ := Sections.lift_open (F := F) (k := k) (e := embed p k K)
    M free C base (WittVector.irreducible p (k := k)).not_isUnit h fin
  obtain ⟨act,sur⟩ := from_open L M.tame b x
  obtain ⟨α,_⟩ := e i
  exact transport (a := L.stable) (b := M.stable_open) act sur α

open Lean in
run_cmd do
  for name in [``special] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
