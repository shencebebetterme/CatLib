/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:27:38 +08:00
-/
import integrations.gln.LiftedCovers
import CatLib.FusionCategory.Frobenius.OpenEtale

/-! # Lifting tame finite covers across characteristic zero -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S T : Subring K} {x y : R} {m n : ℕ}
variable {J I : Type} [Fintype J] {z : J → R} {Z : I → J → Rˣ} {f : I → Rˣ}
    {U : I → Subring K} {V : I → I → Subring K}
variable [IsDomain R] [CharZero R] {U' : I → Subring K} {V' : I → I → Subring K}
    {Z' : I → J → Rˣ} {f' : I → Rˣ}
variable {G : Type} [Group G] {ρ : G →* RingAut R} {φ : G →* RingAut K}
    {F : Frames p r f U V Z}
    {B k : Type} [CommRing B] [Field k] [Algebra k K] {e : B →+* R}

variable [Finite I] [Nonempty I] [IsLocalRing B]
    [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]

theorem lift_open (M : Symmetries m F ρ φ) (free : M.Free)
    (C : Cover k (weights r f) U V) (base : FixedBase k F.atlas e (invariants ρ))
    (nu : ¬ IsUnit (p:B)) (h : OpenRoots m e f Z)
    (fin : ∀ i, Finite (M.stable i).action.range) :
    OpenLift m ρ (openBase e f) F.atlas.openRing ∧
    ∀ i, ∃ α : M.stable_open.action.range ≃* (M.stable i).action.range,
      ∀ g, α (M.stable_open.action.rangeRestrict g) =
        (M.stable i).action.rangeRestrict g := by
  have sur (i) := (lift_cover M C base i).1
  have loc (i) := (lift_cover M C base i).2.1
  have int (i) := (lift_cover M C base i).2.2.1
  have eq := base.open_eq loc
  obtain ⟨i⟩ := ‹Nonempty I›
  have fG := M.open_finite i (sur i)
  exact ⟨⟨M.stable_open,fG,eq,fun x => M.stable_open.integral base.open_sub eq,
    M.open_free free base nu h sur int⟩,fun j => M.open_group j (sur j)⟩

theorem finite_etale (M : Symmetries m F ρ φ) (free : M.Free)
    (C : Cover k (weights r f) U V) (base : FixedBase k F.atlas e (invariants ρ))
    (nu : ¬ IsUnit (p:B)) (h : OpenRoots m e f Z)
    (fin : ∀ i, Finite (M.stable i).action.range) :
    (Subring.inclusion base.open_sub).Finite ∧ (Subring.inclusion base.open_sub).Etale := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let l := e.codRestrict F.atlas.openRing
    (fun b => F.atlas.local_le i (base.le_local i (base_scalar e f i b)))
  have u : IsUnit (m : F.atlas.openRing) := by simpa using (unit_tame nu M.tame).map l
  exact (lift_open M free C base nu h fin).1.etale u

open Lean in
run_cmd do
  for name in [``lift_open, ``finite_etale] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Sections
