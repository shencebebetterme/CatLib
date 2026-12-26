/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.Algebra.Basic

@[expose] public section
/-! # Multiples of the regular element of a commutative fusion ring -/

open Module Matrix Polynomial
open scoped IsMulCommutative

namespace Canon.BasedRing

variable {ι A : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {b : Basis ι ℤ A}
  {σ : ι → ι}

variable {k : Type*} [Field k]

variable (b k) in
/-- The regular representation with scalars extended to `k`. -/
noncomputable abbrev scalarLeftMul : A →+* Matrix ι ι k :=
  (Int.castRingHom k).mapMatrix.comp
    (Algebra.leftMulMatrix b : A →ₐ[ℤ] Matrix ι ι ℤ).toRingHom

section IsAlgClosed

variable [IsAlgClosed k]

/-- Every eigenvalue of the regular representation of a commutative ring at an element is the
value of a character there. -/
theorem exists_ringHom_of_isRoot_charpoly (z : A) {μ : k}
    (hμ : μ ∈ spectrum k (scalarLeftMul b k z)) : ∃ χ : A →+* k, χ z = μ := by
  let S := Algebra.adjoin k (Set.range (scalarLeftMul b k))
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin k (fun x hx y hy => by
    obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := And.intro hx hy
    exact fun _ => (Commute.all a c).map (scalarLeftMul b k))
  let Z : S := ⟨scalarLeftMul b k z, Algebra.subset_adjoin ⟨z, rfl⟩⟩
  have hnu : algebraMap k S μ - Z ∈ nonunits S := fun hu => hμ (hu.map S.val)
  obtain ⟨J, hJ, hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
  let φ : A →+* S :=
    (scalarLeftMul b k).codRestrict S fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have : Field (S ⧸ J) := Ideal.Quotient.field J
  have : Algebra.IsIntegral k S := inferInstance
  have : Algebra.IsIntegral k (S ⧸ J) :=
    ⟨fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J x
      exact (Algebra.IsIntegral.isIntegral y).map (Ideal.Quotient.mkₐ k J)⟩
  let e := RingEquiv.ofBijective (algebraMap k (S ⧸ J))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  refine ⟨e.symm.toRingHom.comp ((Ideal.Quotient.mk J).comp φ), ?_⟩
  change e.symm (Ideal.Quotient.mk J Z) = μ
  rw [RingEquiv.symm_apply_eq]
  change Ideal.Quotient.mk J Z = Ideal.Quotient.mk J (algebraMap k S μ)
  rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact hmem

end IsAlgClosed

end Canon.BasedRing
