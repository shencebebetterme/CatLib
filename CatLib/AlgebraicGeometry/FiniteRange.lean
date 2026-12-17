/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:50:58 +08:00
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Smooth.Field

/-! # Detecting an infinite range by a derivation (EGNO 4.12.1)

A function with infinite range has a transcendental value at a suitable
field-valued point of the product algebra. In characteristic zero a tangent
vector at this point can move that transcendental value.
-/

public section
namespace CatLib

open Polynomial
open scoped nonZeroDivisors

universe u v
variable {k : Type u} [Field k]

/-- An infinite-range function remains transcendental after specialization at
some field-valued point. No characteristic assumption is needed here. -/
theorem exists_transcendental_specialization {I : Type v} (f : I → k)
    (hf : Set.Infinite (Set.range f)) :
    ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K)
      (σ : (I → k) →ₐ[k] K), Transcendental k (σ f) := by
  let S : Submonoid (I → k) := (k[X])⁰.map (aeval f)
  have hd : Disjoint ((⊥ : Ideal (I → k)) : Set (I → k)) S := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p, hp, rfl⟩
    have hz : aeval f p = 0 := h
    apply hf
    apply (Polynomial.finite_setOfPred_isRoot
      (mem_nonZeroDivisors_iff_ne_zero.mp hp)).subset
    rintro _ ⟨i, rfl⟩
    have he := congrFun hz i
    rw [aeval_fn_apply] at he
    exact he
  obtain ⟨P, hP, _, h⟩ := Ideal.exists_le_prime_disjoint _ S hd
  let A := (I → k) ⧸ P
  let K := FractionRing A
  let σ := (IsScalarTower.toAlgHom k A K).comp (Ideal.Quotient.mkₐ k P)
  refine ⟨K, inferInstance, inferInstance, σ, transcendental_iff.mpr ?_⟩
  intro p hp
  rw [aeval_algHom_apply] at hp
  have hz : Ideal.Quotient.mk P (aeval f p) = 0 :=
    (IsFractionRing.injective A K) (by rw [map_zero]; exact hp)
  by_contra hn
  exact Set.disjoint_left.mp h (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩

/-- Every extension of a field of characteristic zero is separably generated.
There is no finite-generation hypothesis. -/
theorem formallySmooth_of_charZero {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] : Algebra.FormallySmooth F E := by
  have := Algebra.charZero_of_charZero F E
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F E
  have := hx.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hx.1

variable [CharZero k] {K : Type*} [Field K] [Algebra k K]

/-- View a transcendental element as a smooth coordinate by factoring through
the field of rational functions. -/
private theorem formallySmooth_aeval {x : K} (hx : Transcendental k x) :
    let := (aeval x : k[X] →ₐ[k] K).toRingHom.toAlgebra
    Algebra.FormallySmooth k[X] K := by
  let := (aeval x : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let F := FractionRing k[X]
  have hi : Function.Injective (algebraMap k[X] K) :=
    transcendental_iff_injective.mp hx
  let := (IsFractionRing.lift hi : F →+* K).toAlgebra
  have : IsScalarTower k[X] F K :=
    .of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap hi p).symm
  have : Algebra.FormallySmooth k[X] F :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth F K := formallySmooth_of_charZero
  exact .comp k[X] F K

/-- A transcendental element of a characteristic-zero field extension has
a partial derivative taking value one on that element. -/
theorem exists_derivation_of_transcendental {x : K} (hx : Transcendental k x) :
    ∃ d : Derivation k K K, d x = 1 := by
  let B := TrivSqZeroExt K K
  let y : B := ⟨x, 1⟩
  -- Choose the two polynomial algebra structures so that X lifts to x + ε.
  let := (aeval x : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let := (aeval y : k[X] →ₐ[k] B).toRingHom.toAlgebra
  let π : B →ₐ[k[X]] K :=
    { (TrivSqZeroExt.fstHom k K K).toRingHom with
      commutes' := fun p ↦ (aeval_algHom_apply (TrivSqZeroExt.fstHom k K K) y p).symm }
  have hs : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hn : IsNilpotent (RingHom.ker π) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq K K⟩
  have : Algebra.FormallySmooth k[X] K := formallySmooth_aeval hx
  let φ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k[X] K) π hs hn
  have hπ (z : K) : (φ z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k[X] K) π hs hn z
  have hy : φ x = y := by
    have h : φ (aeval x (X : k[X])) = aeval y (X : k[X]) := φ.commutes X
    simpa using h
  let φₖ : K →ₐ[k] B := { φ.toRingHom with
    commutes' := fun r ↦ by
      change φ (algebraMap k K r) = algebraMap k B r
      have h : φ (aeval x (C r)) = aeval y (C r) := φ.commutes (C r)
      rw [aeval_C, aeval_C] at h
      exact h }
  let d := ((TrivSqZeroExt.sndHom K K).restrictScalars k).comp φₖ.toLinearMap
  have hmul (a b : K) : d (a * b) = a • d b + b • d a := by
    change (φ (a * b)).snd = a • (φ b).snd + b • (φ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hπ, hπ, op_smul_eq_smul]
  refine ⟨Derivation.mk' d hmul, ?_⟩
  change (φ x).snd = 1
  rw [hy]
  rfl

/-- The derivation detecting an infinite-range function in EGNO 4.12.1.
Both the field and the evaluation point are allowed to depend on the function. -/
theorem exists_derivation_of_infinite_range {I : Type v} (f : I → k)
    (hf : Set.Infinite (Set.range f)) :
    ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K)
      (σ : (I → k) →ₐ[k] K) (d : (I → k) →ₗ[k] K),
      (∀ a b, d (a * b) = σ a * d b + σ b * d a) ∧ d f ≠ 0 := by
  obtain ⟨K, _, _, σ, hσ⟩ := exists_transcendental_specialization f hf
  obtain ⟨d, hd⟩ := exists_derivation_of_transcendental hσ
  refine ⟨K, inferInstance, inferInstance, σ, d.toLinearMap.comp σ.toLinearMap, ?_, ?_⟩
  · intro a b
    change d (σ (a * b)) = σ a * d (σ b) + σ b * d (σ a)
    rw [map_mul, Derivation.leibniz]
    rfl
  · change d (σ f) ≠ 0
    rw [hd]
    exact one_ne_zero

end CatLib
