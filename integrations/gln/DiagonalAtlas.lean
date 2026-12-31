/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:33:50 +08:00
-/
import integrations.gln.TameMonodromy
import CatLib.FusionCategory.Frobenius.DiagonalCover
import CatLib.FusionCategory.Frobenius.LiftedLayers

/-! # Algebraization and complex points of rooted diagonal covers -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open Arrangement
set_option backward.isDefEq.respectTransparency true
open IntermediateField CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Fintype E] {n m p : ℕ}
    [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
    {a y : E → Kˣ} {L : IntermediateField k K}
    {f : ∀ i, Flag k (values a) i n} {c Y : E → (W p K)ˣ}

variable [IsAlgClosed k] [IsAlgClosed K]

theorem algebraized
    [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    (A : Layer m a y L f) (B : LiftData k m a y c Y) :
    A.Algebraized B := by
  have : Nonempty (Choice E) := ⟨anyChoice E⟩
  have fin (i) : Finite (((A.symmetries B).stable i).action.range) := A.finite i
  have h (i) := Sections.lift_cover (A.symmetries B) (A.lift_cover B) (A.lift_base B) i
  exact ⟨(Sections.lift_open (A.symmetries B) (A.free_lift B)
    (A.lift_cover B) (A.lift_base B) (WittVector.irreducible p (k := k)).not_isUnit
    (opens f _ B.root) fin).1,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1⟩

open Diagonal

variable [Algebra (W p k) ℂ] [Algebra (FractionRing (W p k)) ℂ]
    [IsScalarTower (W p k) (FractionRing (W p k)) ℂ] [IsAlgClosure (FractionRing (W p k)) ℂ]

omit [IsAlgClosed K] in
theorem configuration_cover {G : Type} [Group G] {ρ : G →* RingAut (W p K)}
    {S D : Subring (W p K)} {v : Fin n → W p K}
    (params : Parameters (embed p k K) v D (product n (W p k)))
    (t : (m:K) ≠ 0) (M : OpenLift m ρ D S) :
    Realized m (embed p k K) v ρ D S := by
  let _ := params.scalars
  let _ := scalarTower params M.le
  have := params.smooth
  have := params.locally
  obtain ⟨paths,cov⟩ := path_cover (k := k) M t (fun _ => rfl) (fun _ => rfl)
  exact ⟨params,M,paths,cov⟩

open Lean in
run_cmd do
  for name in [``algebraized, ``configuration_cover] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
