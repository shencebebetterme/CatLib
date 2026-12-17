/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:23 +08:00
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! # Generic points of constructible subsets of affine schemes

For constructible `S ⊆ Spec A`, a point `p` lies in the interior of `S`
exactly when every generalization `q ≤ p` belongs to `S`. In particular,
if `S` contains a minimal prime then it contains a neighborhood of that
prime in the ambient spectrum. Chevalley's theorem applies this to the
image of a morphism of finite presentation.

The argument uses Mathlib's affine realization of constructible sets
(Stacks Project, Tag 00F8) and Chevalley's theorem. The criterion itself
requires no Noetherian hypothesis on `A`.
-/

@[expose] public section
namespace CatLib.Affine
open PrimeSpectrum Topology

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Every point of the closure of a constructible set `S ⊆ Spec A` is
a specialization of a single point of `S`. -/
theorem mem_closure_constructible_iff {s : Set (PrimeSpectrum A)} (hs : IsConstructible s)
    (p : PrimeSpectrum A) : p ∈ closure s ↔ ∃ q ∈ s, q ≤ p := by
  constructor
  · obtain ⟨R, _, g, rfl⟩ := exists_range_eq_of_isConstructible hs
    rw [closure_range_comap]
    intro h
    have hk : (⊥ : Ideal R).comap g ≤ p.asIdeal := h
    obtain ⟨J, _, hJ, hle⟩ := p.asIdeal.exists_ideal_comap_le_prime ⊥ hk
    exact ⟨comap g ⟨J, hJ⟩, ⟨⟨J, hJ⟩, rfl⟩, hle⟩
  · rintro ⟨q, hq, hle⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hq)
      (specializes_iff_mem_closure.mp ((le_iff_specializes q p).mp hle))

/-- A constructible set contains a neighborhood of `p` precisely when it
contains every prime ideal lying below `p`. -/
theorem mem_interior_constructible_iff {s : Set (PrimeSpectrum A)} (hs : IsConstructible s)
    (p : PrimeSpectrum A) : p ∈ interior s ↔ ∀ q ≤ p, q ∈ s := by
  rw [interior_eq_compl_closure_compl, Set.mem_compl_iff, mem_closure_constructible_iff hs.compl]
  simp only [Set.mem_compl_iff, not_exists, not_and]
  exact forall_congr' fun _ => not_imp_not

/-- A generic point of an irreducible component lying in a constructible
subset is interior to that subset in the whole affine spectrum. -/
theorem mem_interior_of_minimalPrime {s : Set (PrimeSpectrum A)} (hs : IsConstructible s)
    {p : PrimeSpectrum A} (hp : p.asIdeal ∈ minimalPrimes A) (h : p ∈ s) :
    p ∈ interior s := by
  rw [mem_interior_constructible_iff hs]
  intro q hq
  exact (le_antisymm ((isMin_iff.mpr hp) hq) hq) ▸ h

/-- For a map of finite presentation, each minimal prime hit by
`Spec B → Spec A` has an open neighborhood contained in the image. -/
theorem mem_interior_range_comap_of_finitePresentation {f : A →+* B}
    (hf : f.FinitePresentation) {p : PrimeSpectrum A} (hp : p.asIdeal ∈ minimalPrimes A)
    (h : p ∈ Set.range (comap f)) : p ∈ interior (Set.range (comap f)) :=
  mem_interior_of_minimalPrime (isConstructible_range_comap hf) hp h

/-- If `ker f` is a minimal prime for a morphism of affine algebras with
integral target, the image contains an ambient open neighborhood of `ker f`. -/
theorem ker_mem_interior_range_comap {k : Type*} [Field k] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [IsDomain B]
    (f : A →ₐ[k] B) (h : RingHom.ker f ∈ minimalPrimes A) :
    (⟨RingHom.ker f, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      interior (Set.range (comap f.toRingHom)) := by
  let := Algebra.FiniteType.isNoetherianRing k A
  have hf : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A)
    erw [f.comp_algebraMap, RingHom.finiteType_algebraMap]
    infer_instance
  exact mem_interior_range_comap_of_finitePresentation
    (RingHom.FinitePresentation.of_finiteType.mp hf) h ⟨⟨⊥, inferInstance⟩, rfl⟩

end CatLib.Affine
