/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:21:13 +08:00
-/
import integrations.gln.AffineChebotarev
import integrations.gln.FinitePlaces

/-! # Arithmetic systems on a principal open of affine space

A nonempty chart and an unramified quotient suffice for density.
If the source has bounded prime-to-characteristic inertia, polynomial
curves give a single number field for its traces and unit eigenvalues
at every other coefficient place. The only further hypothesis needed
for gluing on the open group is a trace congruence near the identity.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open scoped Classical

variable {k J A U V : Type} [Field k] [Finite k] [Finite J]
  {t p ℓ r : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
  {D : MvPolynomial J k} {P : NormalExtension (MvPolynomial J k)}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [Group U] {π : P.G →* A} {j : A →* U} {b : ∃ n : ℕ+, Nonempty (Point D t n)}

/-- Surjectivity on each finite quotient with a linear degree bound. -/
theorem affine_slicing (u : P.Unramified D π) (c : Continuous π)
    (onto : Function.Surjective π) (b : ∃ n : ℕ+, Nonempty (Point D t n))
    (a : P.Orders D (j.comp π) r) (hr : 0 < r) (ne : (r : k) ≠ 0)
    (hp : p ≠ t) (hl : ℓ ≠ t) : FiniteSlicing ((u.classes t).tests b) p ℓ j :=
  ((Line.polynomial_maps t c u a hr ne).interpolation b hp hl).finite
    ⟨_,rfl⟩ (dense_affine u c onto b)

variable [T2Space A] [TotallyDisconnectedSpace A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A V}

theorem affine_system (u : P.Unramified D π) (c : Continuous π)
    (onto : Function.Surjective π) (nz : D ≠ 0)
    (a : P.Orders D π r) (hr : 0 < r) (ne : (r : k) ≠ 0)
    (hp : p ≠ t) (hl : ℓ ≠ t) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (ct : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ n : ℕ+, ∀ x : Point D t n, character ρ ((u.classes t).frob n x) ∈ E ∧
        AbsolutelyPureAt ρ ((u.classes t).frob n x) ∧
        UnitsAt ι.toRingHom ρ ((u.classes t).frob n x) := by
  have b := affine_point t nz
  have h := affine_slicing (j := MonoidHom.id A) u c onto b a hr ne hp hl
  have l : Listed ((u.classes t).tests b) := ⟨_,rfl⟩
  obtain ⟨E,fin,field⟩ := h.trace_field (π := ρ) l ι ct ir det
  refine ⟨E,fin,fun n x => ?_⟩
  have m := ((u.classes t).tests b).mem _ n.pos _ ((u.classes t).represents b x)
  exact ⟨field _ m,h.values (π := ρ) l ι ct ir det _ m⟩

theorem affine_glue (u : P.Unramified D π) (c : Continuous π)
    (onto : Function.Surjective π) (a : P.Orders D π r) (hr : 0 < r) (ne : (r : k) ≠ 0)
    (hp : p ≠ t) (hl : ℓ ≠ t) (ct : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible)
    (det : determinantFinite ρ) (near : NearIdentity ι.toRingHom ((u.classes t).tests b).forward ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
      determinantFinite τ ∧ ∀ x ∈ ((u.classes t).tests b).forward, (ρ x).charpoly = (τ x).charpoly :=
  (affine_slicing (j := MonoidHom.id A) u c onto b a hr ne hp hl).glue
    (π := ρ) ⟨_,rfl⟩ ct ir det near

open Lean in
run_cmd do
  for name in [``affine_point, ``affine_slicing, ``affine_system,
      ``affine_glue] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
