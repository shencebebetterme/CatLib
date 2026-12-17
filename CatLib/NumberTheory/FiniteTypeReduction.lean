/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:32:00 +08:00
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Specializing finite coefficient rings

For a finitely generated characteristic-zero domain `R`, the map
`Spec R → Spec ℤ` is open by flatness and finite presentation. Its
image thus contains `D(m)` for some nonzero integer `m`. Choosing a
closed point of a fiber there gives a finite residue field.
-/

@[expose] public section
namespace CatLib
open PrimeSpectrum
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]

omit [IsDomain R] [CharZero R] in
/-- A finitely generated ring has a finite field quotient of characteristic
`p` whenever the image of `p` is a nonunit. -/
theorem finite_residue_of_nonunit {p : ℕ} (hp : p.Prime) (h : ¬ IsUnit (p : R)) :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : CharP L p), Nonempty (R →+* L) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨M,hM,le⟩ := (Ideal.span {(p : R)}).exists_le_maximal
    (mt Ideal.span_singleton_eq_top.mp h)
  have hmem : (p : R) ∈ M := le (Ideal.subset_span (Set.mem_singleton _))
  let L := R ⧸ M
  let := Ideal.Quotient.field M
  have hz : (p : L) = 0 := by simpa [L] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let : CharP L p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let := ZMod.algebra L p
  let : Algebra.FiniteType ℤ L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ M) Ideal.Quotient.mk_surjective
  let : Algebra.FiniteType (ZMod p) L := Algebra.FiniteType.of_restrictScalars_finiteType (R := ℤ) (S := ZMod p) (A := L)
  let := finite_of_finite_type_of_isJacobsonRing (ZMod p) L
  exact ⟨L,inferInstance,Module.finite_of_finite (ZMod p),inferInstance,⟨Ideal.Quotient.mk M⟩⟩

/-- A single nonzero integer bounds the exceptional primes of a finitely
generated domain. No algebraicity of the generators over `ℚ` is required. -/
theorem finiteType_specialization :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ m →
      ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : CharP L p), Nonempty (R →+* L) := by
  let : Algebra.FinitePresentation ℤ R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f := PrimeSpectrum.comap (algebraMap ℤ R)
  have op : IsOpen (Set.range f) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := ℤ) (S := R)).isOpen_range
  let x : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  obtain ⟨_,⟨m,rfl⟩,mem,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp op
    (f x) (Set.mem_range_self _)
  have nz : m ≠ 0 := fun h => mem (h.symm ▸ (f x).asIdeal.zero_mem)
  refine ⟨m,nz,fun p hp nd => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let P : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)},inferInstance⟩
  have hP : P ∈ basicOpen m := fun h => nd (Ideal.mem_span_singleton.mp h)
  obtain ⟨Q,hQ⟩ := sub hP
  have hmem : algebraMap ℤ R (p : ℤ) ∈ Q.asIdeal := by
    change (p : ℤ) ∈ (f Q).asIdeal
    rw [hQ]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply finite_residue_of_nonunit R hp
  intro u
  apply Q.isPrime.ne_top
  exact Ideal.eq_top_of_isUnit_mem _ (by simpa using hmem : (p : R) ∈ Q.asIdeal) u

end CatLib
