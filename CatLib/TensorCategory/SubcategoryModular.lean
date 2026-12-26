/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Modular subcategories and the S-matrix of the ambient category.
-/
public import CatLib.TensorCategory.Pivotal.Ribbon
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.FullSubcategory
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.ThickMonoidal
public import CatLib.TensorCategory.Modular
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section
open CatLib
/-! # Modular subcategories and the S-matrix of the ambient category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

variable [P.IsStableUnderRetracts]

/-- The classes of simple objects of a full subcategory of a locally finite semisimple
category that is stable under retracts correspond to the classes of simple objects of the
ambient category whose representative lies in the subcategory; the representatives of
corresponding classes are isomorphic. -/
theorem _root_.CatLib.SimpleClass.exists_equiv_fullSubcategory [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] :
    ∃ e : SimpleClass P.FullSubcategory ≃ {a : SimpleClass C // P a.rep},
      ∀ a, Nonempty (a.rep.obj ≅ (e a).1.rep) := by
  have hs : ∀ a : SimpleClass P.FullSubcategory, Simple a.rep.obj := fun a =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P a.rep).1 inferInstance
  have hs' : ∀ b : {a : SimpleClass C // P a.rep},
      Simple (⟨b.1.rep, b.2⟩ : P.FullSubcategory) := fun b =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P ⟨b.1.rep, b.2⟩).2
      (inferInstanceAs (Simple b.1.rep))
  have hi : ∀ a : SimpleClass P.FullSubcategory,
      Nonempty ((@SimpleClass.of C _ _ a.rep.obj (hs a)).rep ≅ a.rep.obj) := fun a =>
    @SimpleClass.rep_iso C _ _ a.rep.obj (hs a)
  have hP : ∀ a : SimpleClass P.FullSubcategory,
      P (@SimpleClass.of C _ _ a.rep.obj (hs a)).rep := fun a =>
    P.prop_of_iso (hi a).some.symm a.rep.property
  refine ⟨
    { toFun := fun a => ⟨@SimpleClass.of C _ _ a.rep.obj (hs a), hP a⟩
      invFun := fun b => @SimpleClass.of _ _ _ (⟨b.1.rep, b.2⟩ : P.FullSubcategory) (hs' b)
      left_inv := fun a => ?_
      right_inv := fun b => ?_ }, fun a => ⟨(hi a).some.symm⟩⟩
  · obtain ⟨φ⟩ := @SimpleClass.rep_iso _ _ _
      (⟨(@SimpleClass.of C _ _ a.rep.obj (hs a)).rep, hP a⟩ : P.FullSubcategory)
      (hs' ⟨_, hP a⟩)
    exact SimpleClass.eq_of_nonempty_rep_iso ⟨φ ≪≫ P.isoMk (hi a).some⟩
  · obtain ⟨φ⟩ := @SimpleClass.rep_iso _ _ _
      (⟨b.1.rep, b.2⟩ : P.FullSubcategory) (hs' b)
    exact Subtype.ext (SimpleClass.eq_of_nonempty_rep_iso ⟨(hi _).some ≪≫ P.ι.mapIso φ⟩)

end Scalar

end CatLib.TensorCategory
