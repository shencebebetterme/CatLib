/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:30:56 +08:00
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import CatLib.AlgebraicGeometry.EquationIdeal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Points of a polynomial quotient

The universal property below works before radicalization and over
arbitrary commutative rings. For fields its target is the zero locus.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open MvPolynomial

section Quotients

variable {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R))
  (S : Type*) [CommRing S] [Algebra R S]

/-- An algebra homomorphism from a quotient of a polynomial ring is a
simultaneous solution of exactly the equations in the defining ideal. -/
def quotientPointEquiv :
    ((MvPolynomial σ R ⧸ I) →ₐ[R] S) ≃
      {v : σ → S // ∀ p ∈ I, aeval v p = 0} where
  toFun q := ⟨fun i => q (Ideal.Quotient.mk I (X i)), by
    intro p hp
    let f := q.comp (Ideal.Quotient.mkₐ R I)
    change aeval (f ∘ X) p = 0
    rw [← aeval_unique f]
    change q (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun v := Ideal.Quotient.liftₐ I (aeval v.1) v.2
  left_inv q := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X (R := R) (fun j => q (Ideal.Quotient.mk I (X j))) i
  right_inv v := Subtype.ext (funext (aeval_X (R := R) v.1))

@[simp] theorem quotientPointEquiv_apply (q : (MvPolynomial σ R ⧸ I) →ₐ[R] S) (i : σ) :
    (quotientPointEquiv I S q).val i = q (Ideal.Quotient.mk I (X i)) := rfl

@[simp] theorem quotientPointEquiv_symm_apply
    (v : {v : σ → S // ∀ p ∈ I, aeval v p = 0}) (p : MvPolynomial σ R) :
    (quotientPointEquiv I S).symm v (Ideal.Quotient.mk I p) = aeval v.1 p := rfl

end Quotients

/-- A polynomial ideal in finitely many variables is proper exactly when
it has a common zero over the chosen algebraically closed extension. -/
theorem polynomial_ne_top_iff_extension {k σ : Type*} [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K] :
    I ≠ ⊤ ↔ (zeroLocus K I).Nonempty := by
  have hs : Function.Surjective (aeval : (σ → K) → (MvPolynomial σ k →ₐ[k] K)) :=
    fun φ => ⟨φ ∘ X, (aeval_unique φ).symm⟩
  exact proper_iff_of_point_surjective hs I

theorem polynomial_ne_top_iff {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) :
    I ≠ ⊤ ↔ (zeroLocus k I).Nonempty :=
  polynomial_ne_top_iff_extension I k

variable {k σ : Type*} [Field k]

/-- Extending the coefficient field does not change the solutions in a
fixed extension of the larger field. -/
theorem polynomial_zeroLocus_map (I : Ideal (MvPolynomial σ k)) (K L : Type*)
    [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    zeroLocus L (I.map (MvPolynomial.map (algebraMap k K))) = zeroLocus L I := by
  ext v
  rw [Ideal.map, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image, mem_zeroLocus_iff, aeval_def, eval₂_map,
    ← IsScalarTower.algebraMap_eq k K L]
  rfl

/-- Properness over any field is invariant under scalar extension. -/
theorem polynomial_map_ne_top_iff [Finite σ] (I : Ideal (MvPolynomial σ k))
    (K : Type*) [Field K] [Algebra k K] :
    I.map (MvPolynomial.map (algebraMap k K)) ≠ ⊤ ↔ I ≠ ⊤ := by
  rw [polynomial_ne_top_iff_extension _ (AlgebraicClosure K),
    polynomial_zeroLocus_map I K (AlgebraicClosure K),
    ← polynomial_ne_top_iff_extension]

/-- If the base is already algebraically closed, the existence of a point
is unchanged by an arbitrary field extension. -/
theorem polynomial_zeroLocus_nonempty_extension_iff [Finite σ] [IsAlgClosed k]
    (I : Ideal (MvPolynomial σ k)) (K : Type*) [Field K] [Algebra k K] :
    (zeroLocus K I).Nonempty ↔ (zeroLocus k I).Nonempty := by
  constructor
  · intro h
    apply (polynomial_ne_top_iff I).mp
    intro e
    rw [e, zeroLocus_top] at h
    exact Set.not_nonempty_empty h
  · rintro ⟨v,h⟩
    let q := (quotientPointEquiv I k).symm ⟨v,h⟩
    let w := quotientPointEquiv I K ((Algebra.ofId k K).comp q)
    exact ⟨w.val,w.property⟩

end CatLib.Affine
