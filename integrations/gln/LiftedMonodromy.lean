/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:52:45 +08:00
-/
import integrations.gln.PointExtension
import CatLib.FusionCategory.Frobenius.AnalyticMonodromy

/-! # Complex monodromy recovers the group of a Witt lift -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open scoped TensorProduct

section
variable {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {m : ℕ} {ρ : G →* RingAut R} {D S : Subring R}
    [Algebra B D] [Algebra B S] [Algebra B ℂ] [Algebra.Smooth B D]

theorem analytic (L : OpenLift m ρ D S) (unit : IsUnit (m:S))
    (c : ∀ b : B, (algebraMap B S b).val = (algebraMap B D b).val)
    [IsDomain (ℂ ⊗[B] S)] :
    ConnectedSpace (Point B S) ∧ IsCoveringMap (L.restrict c) := by
  let _ := (Subring.inclusion L.le).toAlgebra
  have : IsScalarTower B D S := IsScalarTower.of_algebraMap_eq fun b => Subtype.ext (c b)
  obtain ⟨fin,et⟩ := L.etale unit
  have := RingHom.finite_algebraMap.mp (show (algebraMap D S).Finite from fin)
  have := (RingHom.etale_algebraMap (R := D) (S := S)).mp et
  exact covering B D S

end

open Witt

variable {p m : ℕ} [Fact p.Prime] {k K G : Type} [Field k] [Field K] [Group G]
    [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p] [Algebra k K] [IsAlgClosed k]
    [Algebra (WittVector p k) ℂ] [Algebra (FractionRing (WittVector p k)) ℂ]
    [IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) ℂ] [IsAlgClosure (FractionRing (WittVector p k)) ℂ]
    {ρ : G →* RingAut (WittVector p K)} {D S : Subring (WittVector p K)} [Algebra (WittVector p k) D] [Algebra (WittVector p k) S]
    [Algebra.Smooth (WittVector p k) D] [LocallyPathConnectedSpace (Point (WittVector p k) D)]
    (L : OpenLift m ρ D S) (t : (m:K) ≠ 0)
    (base : ∀ b, (algebraMap (WittVector p k) D b).val = embed p k K b)
    (c : ∀ b, (algebraMap (WittVector p k) S b).val = (algebraMap (WittVector p k) D b).val)

include t base in
theorem path_cover :
    PathConnectedSpace (Point (WittVector p k) S) ∧ IsCoveringMap (L.restrict c) := by
  have := Witt.geometric (C := ℂ) S.subtype Subtype.val_injective (fun b => (c b).trans (base b))
  have u : IsUnit (m:S) := by
    simpa only [map_natCast] using
      (unit_tame (K := K) (WittVector.irreducible p (k := k)).not_isUnit t).map
        (algebraMap (WittVector p k) S)
  obtain ⟨conn,cov⟩ := analytic L u c
  exact ⟨paths_of_cover cov,cov⟩

include t base in
theorem monodromy (x : Point (WittVector p k) D) :
    ∃ (y : Point (WittVector p k) S) (act : (FundamentalGroup (Point (WittVector p k) D) x)ᵐᵒᵖ →* L.group),
      Point.Monodromy (L.restrict c) y act := by
  obtain ⟨path,cov⟩ := path_cover L t base c
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at t)
  obtain ⟨y,e⟩ := L.onto c x
  exact ⟨y,(L.preserves c).monodromy (L.regular c pos cov) y e⟩

open Lean in
run_cmd do
  for name in [``path_cover, ``monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
