/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:06:05 +08:00
-/
import integrations.gln.BoundedSections
import Lean.Util.CollectAxioms

/-! # Lifting all sufficiently positive sections of a finite cover -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem split_fin {n : ℕ} {w : Fin (n+1) → K}
    {U : Fin (n+1) → Subring K} {T : Fin (n+1) → Fin (n+1) → Subring K}
    (C : Cover k w U T) :
    ∃ N : ℕ, ∀ d ≥ N, Split w U T d := by
  obtain ⟨J,f,m,a,g,h⟩ := C.generators
  let L := generate k w a C.nz
  obtain ⟨q,z⟩ := GradedModule.subsingleton_cohomology_shift_of_isFG
    L.graded ⟨presentation (k := k) (a := a) C.nz⟩
  refine ⟨q.toNat + m,fun d hd => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ d by omega)
  have e : Subsingleton ((L.move d).graded.H 1) := z d (by omega) 1 le_rfl
  intro b hb
  have u (s : Idx n 1) :
      ∃ x, (L.move d).value (Idx.img n s) x = b (s.1 0) - b (s.1 1) := by
    have mem (i) : s.1 i ∈ Idx.img n s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact lower C h (mem 0) (mem 1) (hb _ _)
  obtain ⟨x,hx⟩ := (L.move d).correct e b u
  refine ⟨x,fun i => ?_⟩
  obtain ⟨y,hy⟩ := hx i
  rw [← hy]
  exact upper C g i y

variable {I : Type} [Finite I] [Nonempty I] {w : I → K}
    {U : I → Subring K} {T : I → I → Subring K}

/-- Serre vanishing, in the form needed for the corrections at every precision. -/
theorem split_cover (C : Cover k w U T) : ∃ N : ℕ, ∀ d ≥ N, Split w U T d := by
  let _ := Fintype.ofFinite I
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e := (Fintype.equivFinOfCardEq h).symm
  obtain ⟨N,g⟩ := split_fin (C.reindex e.surjective)
  refine ⟨N,fun d hd b hb => ?_⟩
  obtain ⟨x,hx⟩ := g d hd (b ∘ e) (fun i j => hb _ _)
  refine ⟨x,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hx j

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {p : ℕ} [Fact p.Prime] [CharP K p] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {r : R →+* K} {f : I → Rˣ}

/-- Lift a section without increasing its degree bound. -/
theorem lift (C : Cover k (weights r f) U T) (A : Atlas p r f U T)
    (red : Reduction p r) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ x : K, Bounded (weights r f) U d x →
      ∃ y ∈ A.Section d, r y = x := by
  obtain ⟨N,h⟩ := split_cover C
  exact ⟨N,fun d hd x hx => A.lift red (h d hd) hx⟩

open Lean in
run_cmd do
  for name in [``split_cover, ``lift] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Sections
