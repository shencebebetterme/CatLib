/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:06:55 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.NumberFieldRecoupling
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.Resize
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Number-field forms and complex realizations (EGNO 9.1.8)

The two vacuum identities over the ambient field descend by injectivity.
Thus the recoupling over a number field already yields a rigid split fusion
category. Any embedding of the number field into another algebraically
closed field of characteristic zero preserves the numbered multiplication table.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]

/-- The duality equations for a fixed involution descend along a field
embedding, once the category over the larger field is rigid. -/
def FusionMultiplicity.Rules.Recoupling.rigidFormOfExtension
    {K : Type} [Field K] (f : K →+* k) {I M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] {N : Rules I M} (D : N.Recoupling K)
    [RigidCategory (D.map f).Space] (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    N.RigidForm K where
  data := D
  dual := d
  invol := hd
  uniqueVac := hv
  invertible a := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (((D.map f).rigidForm d hd hv).invertible a).ne_zero
    exact (congrArg f h).trans (map_zero f)
  snake a := f.injective (((D.map f).rigidForm d hd hv).snake a)

/-- A number-field form realizing the prescribed labels after scalar extension. -/
theorem Categorification.exists_numberField_form
    {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [Ring R] {B : BasedRingData I R}
    (Q : Categorification B k C) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ D : Q.rules.RigidForm K,
      ∃ E : (D.map (algebraMap K k)).Space ≌ C, E.functor.Linear k ∧
        Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (GradedVec.line k i) ≅ (Q.indices i).rep) := by
  obtain ⟨K,nf,D,E,lin,⟨mon⟩,lines⟩ := Q.exists_numberField_recoupling
  let := rigidCategoryOfEquivalence E.toAdjunction
  let F := D.rigidFormOfExtension (algebraMap K k) B.dual B.dual_involutive
    (B.unique_vacuum ⟨_,Q.basis_unitClass⟩)
  exact ⟨K,nf,F,E,lin,⟨mon⟩,lines⟩

/-- EGNO Corollary 9.1.8 for arbitrary fusion categories, without
multiplicity restrictions. Both the descended category and its scalar
extension are fusion categories by `RigidForm.fusion`. -/
theorem FusionCategory.exists_numberField_form (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type*) [Category.{0} C] [FusionCategory k C] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ (n m : ℕ) (N : Rules (Fin n) (Fin m))
      (D : N.RigidForm K) (E : (D.map (algebraMap K k)).Space ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let Q := categoryTableCategorification k (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨K,nf,D,E,lin,mon,_⟩ := Q.exists_numberField_form
  exact ⟨K,nf,_,_,Q.rules,D,E,lin,mon⟩

/-- The numbered table can be realized over any algebraically closed
field of characteristic zero. Only the number field of definition needs
to embed in that field. -/
private theorem exists_field_categoryTable_small (k L : Type)
    [Field k] [IsAlgClosed k] [CharZero k] [Field L] [IsAlgClosed L] [CharZero L]
    {C : Type*} [Category.{0} C] [FusionCategory k C]
    {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory L D)
      (f : Fin n ≃ SimpleClass D), categoryTable k e = categoryTable L f := by
  let := Fintype.ofEquiv _ e
  let Q := categoryTableCategorification k e
  obtain ⟨K,nf,A,_⟩ := Q.exists_numberField_form
  let φ : K →ₐ[ℚ] L := IsAlgClosed.lift
  let B := A.map φ.toRingHom
  exact ⟨B.Space, inferInstance, B.fusion, B.data.numbering (Equiv.refl _),
    Q.table_eq_of_rigidForm B (Equiv.refl _)⟩

/-- The numbered table can be realized over any algebraically closed
field of characteristic zero. Only the number field of definition needs
to embed in that field. -/
theorem FusionCategory.exists_field_categoryTable (k L : Type)
    [Field k] [IsAlgClosed k] [CharZero k] [Field L] [IsAlgClosed L] [CharZero L]
    {C : Type*} [Category* C] [FusionCategory k C]
    {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory L D)
      (f : Fin n ≃ SimpleClass D), categoryTable k e = categoryTable L f := by
  obtain ⟨M,c,f,E,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := Functor.additive_of_preserves_binary_products E.functor
  obtain ⟨D,c',f',d,h⟩ := exists_field_categoryTable_small k L
    (e.trans (SimpleClass.equivOfEquivalence E))
  exact ⟨D,c',f',d,(categoryTable_of_equivalence E e).symm.trans h⟩

/-- Complex realization with equality of the original numbered fusion table. -/
theorem FusionCategory.exists_complex_categoryTable (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
    {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (f : Fin n ≃ SimpleClass D), categoryTable k e = categoryTable ℂ f :=
  exists_field_categoryTable k ℂ e

end CatLib
