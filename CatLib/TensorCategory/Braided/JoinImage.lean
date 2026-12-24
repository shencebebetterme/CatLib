/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:34:34 +08:00
-/
module

public import CatLib.TensorCategory.Braided.JoinDimension
public import CatLib.CategoryTheory.Abelian.DelignePresentation

/-! # The image of ordered multiplication in a finite tensor category

Shimizu, Lemma 4.8. The tensor structure on the multiplication functor
suffices even when the ambient category is not braided.
-/

@[expose] public section
namespace CatLib.IsTensorSubcategory
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] {C P : Type*} [Category.{v} C] [Category.{v} P]
    [FiniteTensorCategory k C] [FiniteTensorCategory k P] {S R : ObjectProperty C}
    (h : IsTensorSubcategory S) (r : IsTensorSubcategory R)
    (F : P ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

/-- The image in the sense of subquotients agrees with the product
description and has the intrinsic dimension in Lemma 4.8. -/
theorem image_join_dimension :
    letI := h.finiteTensorCategory k
    letI := r.finiteTensorCategory k
    ∀ (T : DeligneTensorProduct.{v,max (v+1) u} k S.FullSubcategory R.FullSubcategory P),
    (∀ X Y, Nonempty (F.obj (T.tensor.obj.obj (X,Y)) ≅ X.obj ⊗ Y.obj)) →
    subquotientImage F = tensorJoin S R ∧
      (subquotientImage.isTensorSubcategory k F).fpDimension k *
        (h.meet k r).fpDimension k = h.fpDimension k * r.fpDimension k := by
  let := h.finiteTensorCategory k
  let := r.finiteTensorCategory k
  intro T pair
  let := TensorFunctor.colimits k (F := F)
  have eq : subquotientImage F = tensorJoin S R := by
    funext Z
    apply propext
    constructor
    · rintro ⟨W,w⟩
      obtain ⟨⟨X,Y⟩,p,ep⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) W)
      obtain ⟨e⟩ := pair X Y
      exact ⟨_,_,X.property,Y.property,w.trans ⟨_,e.hom,F.map p,inferInstance,inferInstance⟩⟩
    · rintro ⟨X,Y,x,y,w⟩
      obtain ⟨e⟩ := pair ⟨X,x⟩ ⟨Y,y⟩
      exact ⟨_,w.trans ⟨_,e.inv,𝟙 _,inferInstance,inferInstance⟩⟩
  have t : IsTensorSubcategory (tensorJoin S R) := eq ▸ subquotientImage.isTensorSubcategory k F
  exact ⟨eq, by
    rw [fpDimension_congr k _ t eq]
    exact h.join_dimension_of_closed k r t⟩

end CatLib.IsTensorSubcategory
