/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:38:56 +08:00
-/
module

public import CatLib.Algebra.LaurentSpecialization
public import CatLib.RepresentationTheory.Specialization
public import CatLib.RepresentationTheory.Projective.InvariantBlock
public import CatLib.RepresentationTheory.Projective.Generated

/-! # Asymptotic faithfulness by specialization of separated pairings
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open Module LaurentPolynomial Filter

variable {K G M ι : Type*} [Field K] [Group G] [AddCommGroup M] [Module K[T;T⁻¹] M]
    {ψ : ι → G → G → Kˣ}

/-- A generic module acts by operators at a family of parameters. A separating
pairing detects any nonzero vector, and vanishes after specialization if
that vector has zero operator. The spaces and the multipliers can vary
with the level. No independence between the parameters is required. -/
structure HasSeparatedPairings (a : ι → Kˣ) (ρ : Representation K[T;T⁻¹] G M)
    (X : ∀ i, ProjectiveRep (ψ i)) (Q : ∀ i, M →+ End K (X i).V) : Prop where
  equivariant (i : ι) (g : G) (x : M) :
    Q i (ρ g x) = (X i).conjugation (X i) g (Q i x)
  pairing (x : M) (hx : x ≠ 0) :
    ∃ p : M →ₗ[K[T;T⁻¹]] K[T;T⁻¹], p x ≠ 0 ∧
      ∀ i, Q i x = 0 → eval₂ (RingHom.id K) (a i) (p x) = 0

namespace HasSeparatedPairings

variable {a : ι → Kˣ} {ρ : Representation K[T;T⁻¹] G M} {X : ∀ i, ProjectiveRep (ψ i)}
    {Q : ∀ i, M →+ End K (X i).V} (h : HasSeparatedPairings a ρ X Q) {g : G}

include h

/-- Only finitely many distinct parameters can kill a nonzero vector. -/
theorem finite_zero {x : M} (hx : x ≠ 0) : (a '' {i | Q i x = 0}).Finite := by
  obtain ⟨p, hp, hq⟩ := h.pairing x hx
  apply (eventually_cofinite.mp (eventually_eval₂_ne_zero hp)).subset
  rintro _ ⟨i,hi,rfl⟩
  exact fun hn => hn (hq i hi)

/-- Every element moving a generic vector is detected projectively
outside a finite set of parameters. -/
theorem finite_kernel (hg : ρ g ≠ 1) :
    (a '' {i | (X i).conjugation (X i) g = 1}).Finite := by
  obtain ⟨x,hx⟩ : ∃ x, ρ g x ≠ x := by
    by_contra! ht
    exact hg (LinearMap.ext ht)
  apply (h.finite_zero (sub_ne_zero.mpr hx)).subset
  rintro _ ⟨i,hi,rfl⟩
  change (X i).conjugation (X i) g = 1 at hi
  refine ⟨i, ?_, rfl⟩
  change Q i (ρ g x - x) = 0
  rw [map_sub,h.equivariant,hi]
  exact sub_self _

/-- A single cutoff works simultaneously for all primitive roots
of each sufficiently large order. -/
theorem eventually_detected (hg : ρ g ≠ 1) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ i, IsPrimitiveRoot (a i) m →
      (X i).conjugation (X i) g ≠ 1 := by
  obtain ⟨n,hn⟩ := (h.finite_kernel hg).eventually_cofinite_notMem.isPrimitiveRoot
  exact ⟨n, fun m hm i hi he => hn m hm (a i) hi ⟨i,he,rfl⟩⟩

/-- Movement after any base change suffices, including a formal
deformation. The two representations may have unrelated scalars. -/
theorem eventually_detected_of_specialization {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {σ : Representation R G N} {π : M →+ N}
    (hπ : Submodule.span R (Set.range π) = ⊤) (he : ∀ x, π (ρ g x) = σ g (π x))
    (hg : σ g ≠ 1) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ i, IsPrimitiveRoot (a i) m →
      (X i).conjugation (X i) g ≠ 1 :=
  h.eventually_detected fun hρ => hg (Representation.eq_one_of_span hπ he hρ)

/-- Trivial action on the generic module implies projectively trivial
action at every level where the operators generate the full algebra. -/
theorem kernel_specializes (hg : ρ g = 1) (i : ι)
    (hQ : Algebra.adjoin K (Set.range (Q i)) = ⊤) :
    (X i).conjugation (X i) g = 1 := by
  have hcomm (x : M) : (X i).ρ g * Q i x = Q i x * (X i).ρ g := by
    have hs := (h.equivariant i g x).symm
    rw [hg] at hs
    exact LinearMap.ext fun v => (((X i).conjugation_eq_iff (X i) g (Q i x)).mp hs v).symm
  obtain ⟨c,hc⟩ := (X i).eq_smul_of_intertwines 1 (AlgHom.id K _)
    Function.surjective_id (Q i) hQ (Q i) ((X i).ρ g)
    (fun _ => by simp) hcomm
  rw [(X i).ρ_one] at hc
  simpa only [pow_one] using ((X i).conjugation_pow_eq_one_iff g 1).mpr
    ⟨c, by simpa using hc⟩

/-- The common projective kernel on *any* infinite set of distinct
parameters is exactly the generic kernel. -/
theorem kernel_iff {S : Set ι} (hS : (a '' S).Infinite)
    (hQ : ∀ i ∈ S, Algebra.adjoin K (Set.range (Q i)) = ⊤) :
    (∀ i ∈ S, (X i).conjugation (X i) g = 1) ↔ ρ g = 1 := by
  refine ⟨fun hs => Classical.byContradiction fun hn => hS ?_,
    fun hg i hi => h.kernel_specializes hg i (hQ i hi)⟩
  exact (h.finite_kernel hn).subset (Set.image_mono fun i hi => hs i hi)

end HasSeparatedPairings

end CatLib.ProjectiveRep
