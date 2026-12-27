/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:31:29 +08:00
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Module.Torsion.Basic

/-! # Bases after semilocal scalar extension

A finite flat module over a domain has constant rank. Its scalar
extension to a semilocal algebra is therefore free of that rank.
In particular, reductions of a full lattice over a Dedekind domain
have bases even when the original lattice need not be free.
-/

@[expose] public section
open Module TensorProduct

section
variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Flat R M]

theorem Module.rankAtStalk_baseChange_domain (S : Type*) [CommRing S] [Algebra R S]
    (p : PrimeSpectrum S) :
    rankAtStalk (S ⊗[R] M) p = finrank R M := by
  rw [rankAtStalk_baseChange, rankAtStalk_eq, Ideal.finrank_fiber_eq_finrank]

theorem Module.basis_baseChange_semilocal (S : Type*) [CommRing S] [Algebra R S]
    [Finite (MaximalSpectrum S)] :
    Nonempty (Basis (Fin (finrank R M)) S (S ⊗[R] M)) := by
  apply nonempty_basis_of_flat_of_finrank_eq
  intro P
  let : Field (S ⧸ P.1) := Ideal.Quotient.field _
  let p : PrimeSpectrum (S ⧸ P.1) := ⟨⊥, inferInstance⟩
  have h := rankAtStalk_baseChange (R := S) (M := S ⊗[R] M) p
  rw [rankAtStalk_eq_finrank_of_free, rankAtStalk_baseChange_domain] at h
  exact h

theorem Module.basis_modIdeal_of_flat (I : Ideal R) [Finite (R ⧸ I)] :
    Nonempty (Basis (Fin (finrank R M)) (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) := by
  obtain ⟨b⟩ := basis_baseChange_semilocal (R := R) (M := M) (R ⧸ I)
  exact ⟨b.map ((quotTensorEquivQuotSMul M I).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)⟩

end

namespace Submodule
variable {R V : Type*} [CommRing R] [IsDedekindDomain R] [AddCommGroup V] [Module R V]

theorem IsLattice.basis_modIdeal (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module K V] [IsScalarTower R K V] (L : Submodule R V) [IsLattice K L]
    (I : Ideal R) [Finite (R ⧸ I)] :
    Nonempty (Basis (Fin (finrank K V)) (R ⧸ I) (L ⧸ I • (⊤ : Submodule R L))) := by
  have := IsTorsionFree.trans_faithfulSMul R K V
  have e := L.tensorEquivSpan K
  have h : finrank K V = finrank R L := by
    rw [← finrank_top K V, ← IsLattice.span_eq_top (M := L), ← e.finrank_eq]
    exact (TensorProduct.isBaseChange R L K).finrank_eq
  rw [h]
  exact basis_modIdeal_of_flat I

end Submodule
