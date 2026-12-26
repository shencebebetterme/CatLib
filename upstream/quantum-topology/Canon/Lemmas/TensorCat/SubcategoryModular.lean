/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Modular subcategories and the S-matrix of the ambient category.
-/
public import Canon.Lemmas.Pivotal.Ribbon
public import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
public import Canon.Lemmas.TensorCat.EndScalar
public import Canon.Lemmas.TensorCat.FullSubcategory
public import Canon.Lemmas.TensorCat.SimpleClass
public import Canon.Lemmas.TensorCat.ThickMonoidal
public import Canon.TensorCat.Modular
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section
/-! # Modular subcategories and the S-matrix of the ambient category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

variable [P.IsStableUnderRetracts]

/-- The classes of simple objects of a full subcategory of a locally finite semisimple
category that is stable under retracts correspond to the classes of simple objects of the
ambient category whose representative lies in the subcategory; the representatives of
corresponding classes are isomorphic. -/
theorem SimpleClass.exists_equiv_fullSubcategory [IsLocallyFinite k C] [IsSemisimple C] :
    ∃ e : SimpleClass P.FullSubcategory ≃ {a : SimpleClass C // P a.out},
      ∀ a, Nonempty (a.out.obj ≅ (e a).1.out) := by
  have hs : ∀ a : SimpleClass P.FullSubcategory, Simple a.out.obj := fun a =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P a.out).1 inferInstance
  have hs' : ∀ b : {a : SimpleClass C // P a.out},
      Simple (⟨b.1.out, b.2⟩ : P.FullSubcategory) := fun b =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P ⟨b.1.out, b.2⟩).2
      (inferInstanceAs (Simple b.1.out))
  have hi : ∀ a : SimpleClass P.FullSubcategory,
      Nonempty ((@SimpleClass.mk C _ _ a.out.obj (hs a)).out ≅ a.out.obj) := fun a =>
    @SimpleClass.nonempty_out_mk_iso C _ _ a.out.obj (hs a)
  have hP : ∀ a : SimpleClass P.FullSubcategory,
      P (@SimpleClass.mk C _ _ a.out.obj (hs a)).out := fun a =>
    P.prop_of_iso (hi a).some.symm a.out.property
  refine ⟨
    { toFun := fun a => ⟨@SimpleClass.mk C _ _ a.out.obj (hs a), hP a⟩
      invFun := fun b => @SimpleClass.mk _ _ _ (⟨b.1.out, b.2⟩ : P.FullSubcategory) (hs' b)
      left_inv := fun a => ?_
      right_inv := fun b => ?_ }, fun a => ⟨(hi a).some.symm⟩⟩
  · obtain ⟨φ⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _
      (⟨(@SimpleClass.mk C _ _ a.out.obj (hs a)).out, hP a⟩ : P.FullSubcategory)
      (hs' ⟨_, hP a⟩)
    exact SimpleClass.eq_of_nonempty_out_iso ⟨φ ≪≫ P.isoMk (hi a).some⟩
  · obtain ⟨φ⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _
      (⟨b.1.out, b.2⟩ : P.FullSubcategory) (hs' b)
    exact Subtype.ext (SimpleClass.eq_of_nonempty_out_iso ⟨(hi _).some ≪≫ P.ι.mapIso φ⟩)

end Scalar

end TensorCat
