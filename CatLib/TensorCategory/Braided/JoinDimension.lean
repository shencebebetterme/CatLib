/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:30:40 +08:00
-/
module

public import CatLib.TensorCategory.Braided.TensorJoin
public import CatLib.TensorCategory.ExactSequence.FiveLemma

/-! # The dimension formula for the join and intersection of full tensor subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorSubcategory
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory FiniteFactorization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {S R : ObjectProperty C} (h : IsTensorSubcategory S)
    (r : IsTensorSubcategory R)

theorem dimension_of_image {A : Type*} [Category* A] [FiniteTensorCategory k A]
    (F : A ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full]
    (eq : S = F.essImage) : h.fpDimension k = globalFPDim k A := by
  rw [h.fpDimension_congr k (subquotientImage.isTensorSubcategory k F)
    (eq.trans (TensorFunctor.essImage_eq k F))]
  exact (IsTensorFunctor.canonicalImageDimension k F).1.mpr inferInstance

/-- The ordered product formula only needs closure of the subquotients
of pairs under the tensor operations. -/
theorem join_dimension_of_closed (t : IsTensorSubcategory (tensorJoin S R)) :
    t.fpDimension k * (h.meet k r).fpDimension k =
    h.fpDimension k * r.fpDimension k := by
  let J := tensorJoin S R
  let := h.isMonoidal
  let := r.isMonoidal
  let := t.isMonoidal
  let := h.finiteTensorCategory k
  let := r.finiteTensorCategory k
  let := t.finiteTensorCategory k
  let a : S ≤ J := le_join_left k r
  let b : R ≤ J := le_join_right k h
  let i := ObjectProperty.ιOfLE a
  let j := ObjectProperty.ιOfLE b
  let : i.Additive := ⟨by intros; rfl⟩
  let : j.Additive := ⟨by intros; rfl⟩
  let := h.inclusion_tensor k t a
  let := r.inclusion_tensor k t b
  have all (Z : J.FullSubcategory) : Orbit (k := k) i j Z := by
    obtain ⟨X,Y,x,y,U,m,p,hm,hp⟩ := Z.property
    have u : J U := t.subquotient ⟨_,m,𝟙 _,hm,inferInstance⟩ (t.tensor (a X x) (b Y y))
    exact ⟨⟨X,x⟩,⟨Y,y⟩,⟨U,u⟩,J.homMk m,J.homMk p,
      J.ι.mono_of_mono_map (by exact hm),J.ι.epi_of_epi_map (by exact hp)⟩
  let W : ObjectProperty S.FullSubcategory := fun X => j.essImage (i.obj X)
  let w := (TensorFunctor.image_subcategory k j).pullback i
  let := w.isMonoidal
  let := w.finiteTensorCategory k
  let := w.isTensorFunctor_inclusion k
  let := h.isTensorFunctor_inclusion k
  let F := W.ι ⋙ S.ι
  let := IsTensorFunctor.compose k W.ι S.ι
  have eq : S ⊓ R = F.essImage := by
    funext X
    apply propext
    constructor
    · intro x
      let U : S.FullSubcategory := ⟨X,x.1⟩
      let V : R.FullSubcategory := ⟨X,x.2⟩
      have u : W U := ⟨V,⟨Iso.refl _⟩⟩
      exact ⟨⟨U,u⟩,⟨Iso.refl _⟩⟩
    · rintro ⟨Y,⟨e⟩⟩
      obtain ⟨V,⟨f⟩⟩ := Y.property
      exact ⟨h.ofIso e.symm Y.obj.property,r.ofIso (J.ι.mapIso f ≪≫ e).symm V.property⟩
  rw [(h.meet k r).dimension_of_image k F eq]
  exact (dimension_of_exhaustion all).symm

/-- Shimizu, Lemma 4.8 in a braided ambient category. -/
theorem join_dimension [BraidedCategory C] :
    (h.join k r).fpDimension k * (h.meet k r).fpDimension k =
    h.fpDimension k * r.fpDimension k :=
  h.join_dimension_of_closed k r (h.join k r)

end CatLib.IsTensorSubcategory
