/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:24:04 +08:00
-/
import integrations.gln.AlgebraicCharts
import CatLib.FusionCategory.Frobenius.WittAtlas
import CatLib.FusionCategory.Frobenius.ChartInertia

/-! # Lifting the finite cover and all its deck transformations -/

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
variable {k B : Type} [Field k] [Algebra k K] [CommRing B] {e : B →+* R}
    [Finite I] [IsAdicComplete (Ideal.span {(p:B)}) B] [IsAdicComplete (Ideal.span {(p:R)}) R]

/-- A finite group on the special chart acts as the same group on its algebraic lift.
The lifted ring is integral over the ring of coordinate ratios. -/
theorem lift_cover (M : Symmetries m F ρ φ)
    (C : Cover k (weights r f) U V) (base : FixedBase k F.atlas e (invariants ρ))
    (i : I) [Finite (M.stable i).action.range] :
    (F.atlas.localRing i).map r = U i ∧
    F.atlas.localRing i ⊓ invariants ρ = baseRing e f i ∧
    (∀ x ∈ F.atlas.localRing i, IsIntegral (baseRing e f i) x) ∧
    ∃ α : (M.local_stable i).action.range ≃* (M.stable i).action.range,
      ∀ g, α ((M.local_stable i).action.rangeRestrict g) =
        (M.stable i).action.rangeRestrict g := by
  obtain ⟨onto,_,eq⟩ := algebraize F.red C base i
  exact ⟨onto,eq,fun _ => M.integral i onto eq,M.group i onto⟩

open Lean in
run_cmd do
  for name in [``lift_cover, ``Symmetries.inertia, ``Witt.base] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Sections
