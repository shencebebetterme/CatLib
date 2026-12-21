/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:41:03 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.DefectBound
public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums
public import CatLib.TensorCategory.FiniteTensor

/-! # Support of projectives with nonprojective image

A nonzero map from a simple cover to an object with projective image
forces the image of the cover to be projective. Tensor the image
factorization with a projective covering the unit to split the inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveLifting
open CategoryTheory Category Limits MonoidalCategory Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] (F : C ⥤ D) [F.Monoidal]

theorem image_tensor (X Q : C) (h : Projective (F.obj Q)) :
    Projective (F.obj (X ⊗ Q)) :=
  Projective.of_iso (μIso F X Q) (projective_tensor_left _ _)

theorem tensor_orthogonal {R : C} (h : Orthogonal F R) (X : C) :
    Orthogonal F (X ⊗ R) := by
  intro Q hp a
  apply (tensorLeftHomEquiv R (ᘁX) X Q).injective
  rw [h _ (image_tensor k F _ Q hp) (tensorLeftHomEquiv _ _ _ _ a)]
  simp [tensorLeftHomEquiv]

def sectionOfEpi {U V : C} [Projective V] (f : U ⟶ V) [Epi f] : Retract V U :=
  ⟨Projective.factorThru (𝟙 V) f,f,Projective.factorThru_comp _ _⟩

theorem cover_orthogonal (P : SimpleProjectiveCovers C) (i : SimpleClass C)
    (h : ¬ Projective (F.obj (P.obj i))) : Orthogonal F (P.obj i) := by
  intro Q hp a
  by_contra ha
  have nz : ¬ IsZero (image a) := by
    intro hz
    exact ha ((image.fac a).symm.trans (by rw [hz.eq_zero_of_src (image.ι a),comp_zero]))
  obtain ⟨j,q,hq⟩ := (LocallyFinite.finite_length (k := k) _).exists_epi_simple nz
  obtain ⟨g,hg⟩ := (P.isCover i).factors_to_simple k (factorThruImage a ≫ q)
  have ng : g ≠ 0 := by
    intro z
    exact Simple.not_isZero _ (IsZero.of_epi_eq_zero _ (hg.symm.trans (by rw [z,comp_zero])))
  have := isIso_of_hom_simple ng
  let G := Projective.over (𝟙_ C)
  have := projective_tensor_right G (image a)
  let s := tensorLeftSplitMono G (image.ι a)
  let r : Retract (G ⊗ image a) (G ⊗ Q) :=
    ⟨_,s.retraction,s.id⟩
  have := image_tensor k F G Q hp
  have := (r.map F).projective
  let p : G ⊗ image a ⟶ i.rep := (tensorRight (image a)).map (Projective.π (𝟙_ C)) ≫
    (λ_ _).hom ≫ q ≫ inv g
  have := (P.isCover i).epi
  let t := Projective.factorThru p (P.π i)
  have : Epi (t ≫ P.π i) := by
    rw [show t ≫ P.π i = p from Projective.factorThru_comp ..]
    let := (tensorRightAdjunction (image a) (image a)ᘁ).isLeftAdjoint
    have := (tensorRight (image a)).map_epi (Projective.π (𝟙_ C))
    exact epi_comp ((tensorRight (image a)).map (Projective.π (𝟙_ C))) ((λ_ _).hom ≫ q ≫ inv g)
  have := (P.isCover i).epi_of_comp k t
  have := P.projective i
  exact h ((sectionOfEpi t).map F).projective

end CatLib.ProjectiveLifting
