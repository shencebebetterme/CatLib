/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:26:50 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.HopfSpecializations
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The generic Hopf algebra has algebraic structure constants in a suitable basis

A dense class of algebraic specializations suffices. The matrix entries
witnessing isomorphism to a fixed fiber generate a finite type algebra over
the coefficient ring. Since the class is dense, the coefficient ring still
embeds in that algebra. The generic-point Nullstellensatz then gives the
isomorphism over the original field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra BialgebraTable
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H A ι : Type*} [Field k] [IsAlgClosed k] [Ring A] [Ring H] [HopfAlgebra k H]
    [Fintype ι] [DecidableEq ι]

section
variable (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra K k]
    (S : Subalgebra K k) [Algebra.FiniteType K S] [HopfAlgebra S A]
    (b : Basis ι S A) (t : A)
    (ht : ∀ x, x * t = Coalgebra.counit (R := S) x • t) (hn : Coalgebra.counit (R := S) t = 1)

include ht hn in
/-- The table over k is equivalent to a table over the algebraically closed
ground field K, even when k has larger transcendence degree. -/
theorem generic_equivalent_specialization :
    ∃ y : S →ₐ[K] K, Equivalent ((ofBasis b).map (algebraMap S k))
      ((ofBasis b).map ((algebraMap K k).comp y.toRingHom)) := by
  obtain ⟨y, hy⟩ := dense_specialization K b t ht hn
  let X := { x : S →ₐ[K] K // Equivalent ((ofBasis b).map x.toRingHom)
    ((ofBasis b).map y.toRingHom) }
  let f (x : X) := (algebraMap K k).comp x.val.toRingHom
  let q := (algebraMap K S).comp y.toRingHom
  have sep (a : S) (h : ∀ x, f x a = 0) : a = 0 := by
    apply hy
    intro x hx
    exact (algebraMap K k).injective ((h ⟨x,hx⟩).trans (map_zero _).symm)
  have iso (x : X) : Equivalent ((ofBasis b).map (f x)) (((ofBasis b).map q).map (f x)) := by
    have eq : (f x).comp q = (algebraMap K k).comp y.toRingHom := by
      ext a
      change algebraMap K k (x.val (algebraMap K S (y a))) = _
      rw [x.val.commutes, Algebra.algebraMap_self_apply]
      rfl
    rw [map_map, eq]
    exact x.property.map (algebraMap K k)
  have h := equivalent_of_dense (algebraMap S k) Subtype.val_injective f sep iso
  have eq : (algebraMap S k).comp q = (algebraMap K k).comp y.toRingHom := by
    ext a
    exact (IsScalarTower.algebraMap_apply K S k (y a)).symm
  rw [map_map, eq] at h
  exact ⟨y,h⟩

end

omit [IsAlgClosed k] in
/-- Separate the specialized scalar map from the original inclusion of
the ring of definition. -/
private theorem specialize_table {R : Type*} [CommRing R] [HopfAlgebra R A] [CharZero k]
    (b : Basis ι k H) (c : Basis ι R A) (f : R →+* k) (h : ∀ a, IsIntegral ℚ (f a))
    (ht : Equivalent (ofBasis b) ((ofBasis c).map f)) :
    ∃ E : IntermediateField ℚ k, NumberField E ∧ ∃ c : Basis ι k H, DefinedOver E c := by
  let := f.toAlgebra
  exact exists_numberField_of_specialization b c h ht

/-- EGNO 9.1.8, basis formulation. All five structure maps have coefficients
in a common number field. The auxiliary algebraic closure of ℚ is small,
independently of the universes of H and k. -/
theorem exists_numberField_basis [CharZero k] [IsSemisimpleRing H] (b : Basis ι k H) :
    ∃ E : IntermediateField ℚ k, NumberField E ∧ ∃ c : Basis ι k H, DefinedOver E c := by
  let K := AlgebraicClosure ℚ
  let e : K →ₐ[ℚ] k := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  obtain ⟨S, ft, d, t, ht, hn⟩ := exists_semisimple_model b K
  let := d.hopf
  obtain ⟨y, hy⟩ := generic_equivalent_specialization K S d.model.source t ht hn
  rw [d.table_eq] at hy
  let f := (algebraMap K k).comp y.toRingHom
  have h (a : S) : IsIntegral ℚ (f a) :=
    IsIntegral.map e (Algebra.IsIntegral.isIntegral (y a))
  exact specialize_table b d.model.source f h hy

end CatLib.ScalarDescent
