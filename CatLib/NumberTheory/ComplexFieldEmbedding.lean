/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:56:49 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Embedding small characteristic-zero fields into ℂ

A set injection into ℂ suffices. Put a transcendence basis into one of
ℂ, then extend the resulting map of rational function fields algebraically.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Cardinal
open scoped Cardinal

/-- Every characteristic-zero field of cardinality at most the continuum
embeds as a field in ℂ. The ambient universes may differ. -/
theorem exists_complex_ringHom_of_embedding (k : Type*) [Field k] [CharZero k] (e : k ↪ ℂ) :
    Nonempty (k →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have card : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    (fun x : t => (x : ℂ)) ht (by simp) (by rw [Cardinal.mk_complex]; exact Cardinal.cantor _)
  let f : s ↪ t := (Function.Embedding.subtype s).trans (e.trans (Cardinal.eq.mp card).some.toEmbedding)
  have hi := ht.1.comp f f.injective
  let E := Algebra.adjoin ℚ (Set.range (fun x : s => (x : k)))
  let h : E →+* ℂ := (MvPolynomial.aeval (fun i : s => ((f i : t) : ℂ))).toRingHom.comp hs.1.aevalEquiv.symm.toRingEquiv.toRingHom
  let := h.toAlgebra
  have inj : Function.Injective h := (algebraicIndependent_iff_injective_aeval.mp hi).comp hs.1.aevalEquiv.symm.injective
  let : FaithfulSMul E ℂ := (faithfulSMul_iff_algebraMap_injective E ℂ).mpr inj
  let : Algebra.IsAlgebraic E k := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := E) (S := k) (M := ℂ)).toRingHom⟩

/-- In particular no embedding needs to be chosen as data for a countable field. -/
theorem exists_complex_ringHom_of_countable (k : Type*) [Field k] [CharZero k] [Countable k] :
    Nonempty (k →+* ℂ) := by
  obtain ⟨i⟩ := countable_iff_nonempty_embedding.mp ‹Countable k›
  exact exists_complex_ringHom_of_embedding k (i.trans ⟨((↑) : ℕ → ℂ),Nat.cast_injective⟩)

end CatLib
