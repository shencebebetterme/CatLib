/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:40:10 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AsymptoticFaithfulness
public import CatLib.Models.SlTwo.LocalParameter

/-! # Classical and formal tests for projective asymptotic faithfulness
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.HasSeparatedPairings
open Module LaurentPolynomial Filter

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module ℂ[T;T⁻¹] M]
    {ψ : ι → G → G → ℂˣ} {a : ι → ℂˣ}
    {ρ : Representation ℂ[T;T⁻¹] G M} {X : ∀ i, ProjectiveRep (ψ i)}
    {Q : ∀ i, M →+ End ℂ (X i).V} (h : HasSeparatedPairings a ρ X Q)

include h

/-- A moved formal vector detects the element at every sufficiently large
local parameter, with a cutoff independent of the implementation of the action. -/
theorem eventually_detected_local {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {σ : Representation R G N} {π : M →+ N} {g : G}
    (hπ : Submodule.span R (Set.range π) = ⊤) (he : ∀ x, π (ρ g x) = σ g (π x))
    {x : N} (hx : σ g x ≠ x) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ i, a i = -(Circle.toUnits (Circle.exp (Real.pi / (2 * k)))) →
      (X i).conjugation (X i) g ≠ 1 := by
  obtain ⟨n,hn⟩ := h.eventually_detected_of_specialization hπ he
    (fun hg => hx (LinearMap.congr_fun hg x))
  refine ⟨n+1, fun k hk i hi => hn (4*k) (by omega) i ?_⟩
  rw [hi]
  exact SlTwo.Bracket.isPrimitiveRoot_neg_toUnits_exp (by omega)

/-- If the classical action at minus one has kernel the centre, and central
elements have finite order on the generic module, then the projective kernels
have intersection the centre on every infinite set of parameters. Every
noncentral element is detected uniformly over all sufficiently large levels. -/
theorem asymptotic_faithfulness {N : Type*} [AddCommGroup N] [Module ℂ N]
    {σ : Representation ℂ G N} {π : M →+ N}
    (hπ : Submodule.span ℂ (Set.range π) = ⊤)
    (hker : ∀ x, π x = 0 →
      x ∈ (RingHom.ker (eval₂ (RingHom.id ℂ) (-1)) • ⊤ : Submodule ℂ[T;T⁻¹] M))
    (he : ∀ g x, π (ρ g x) = σ g (π x))
    (hσ : ∀ g, σ g = 1 ↔ g ∈ Subgroup.center G)
    (hf : ∀ g ∈ Subgroup.center G, ∃ m : ℕ, 0 < m ∧ ρ g ^ m = 1)
    (hQ : ∀ i, Algebra.adjoin ℂ (Set.range (Q i)) = ⊤) :
    (∀ g ∈ Subgroup.center G, ∀ i, (X i).conjugation (X i) g = 1) ∧
    (∀ g ∉ Subgroup.center G, ∃ n : ℕ, ∀ k ≥ n, ∀ i, IsPrimitiveRoot (a i) (4*k) →
      (X i).conjugation (X i) g ≠ 1) ∧
    (∀ S : Set ι, (a '' S).Infinite → ∀ g,
      (∀ i ∈ S, (X i).conjugation (X i) g = 1) ↔ g ∈ Subgroup.center G) := by
  have hρ (g : G) : ρ g = 1 ↔ g ∈ Subgroup.center G := by
    refine ⟨fun hg => (hσ g).mp (Representation.eq_one_of_span hπ (he g) hg), fun hg => ?_⟩
    obtain ⟨m,hm,hf'⟩ := hf g hg
    have := LaurentPolynomial.isNoetherianRing ℂ
    refine Representation.eq_one_of_congruence (RingHom.ker_ne_top _) hker
      (he g) ((hσ g).mpr hg) hf' (isUnit_natCast hm) ?_
    intro x hx
    obtain ⟨p,hp,_⟩ := h.pairing x hx
    exact ⟨p,hp⟩
  refine ⟨fun g hg i => h.kernel_specializes ((hρ g).mpr hg) i (hQ i), ?_,
    fun S hS g => (h.kernel_iff hS (fun i _ => hQ i)).trans (hρ g)⟩
  intro g hg
  obtain ⟨n,hn⟩ := h.eventually_detected (mt (hρ g).mp hg)
  exact ⟨n, fun k hk => hn (4*k) (by omega)⟩

end CatLib.ProjectiveRep.HasSeparatedPairings
