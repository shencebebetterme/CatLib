/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:54:05 +08:00
-/
module

public import CatLib.TensorCategory.Center.RexLift
public import CatLib.TensorCategory.Module.Dual.RexMonoidal
public import CatLib.TensorCategory.Module.Dual.RexParameter

/-! # Braided extension from a finite Deligne product to a nonrigid center -/
@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe v
variable {k : Type*} [Field k]
    {C D E M : Type (v + 1)} [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} M]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]
    [AdmitsFiniteAbelian k C] [AdmitsFiniteAbelian k D]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
    {K : C × D ⥤ E}

theorem isRexDense_curry (h : IsDeligneTensorProduct k (Functor.curry.obj K)) :
    IsRexDense k K := by
  have d := h.isRexDense
  rwa [Functor.uncurry_obj_curry_obj] at d

/-- Restriction along the exterior product is essentially surjective for
right exact bilinear functors valued in the center. -/
theorem exists_centerExtension (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M))
    {G : C × D ⥤ Center M} (hg : IsRightExactBilinear k (Functor.curry.obj G)) :
    ∃ F : E ⥤ Center M, IsRightExactLinear k F ∧ Nonempty (K ⋙ F ≅ G) := by
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  have hforget : IsRightExactLinear k (Center.forget M) :=
    ⟨inferInstance, inferInstance, (finiteColimits_center hm).2.1⟩
  obtain ⟨H,hH,⟨i⟩⟩ := h.exists_functor_iso_uncurry ab
    ((Functor.const (Discrete Unit)).obj (G ⋙ Center.forget M)) (fun _ => hg.postcomp hforget)
  rw [Functor.uncurry_obj_curry_obj] at i
  obtain ⟨F,hF,_,j⟩ := h.isRexDense_curry.exists_centerLift ab hm (hH ⟨()⟩) (G := G) (i.app ⟨()⟩)
  exact ⟨F,hF,j⟩

variable [MonoidalCategory (C × D)] [BraidedCategory (C × D)]
    [MonoidalCategory E] [BraidedCategory E] [K.Braided]

theorem exists_braidedCenterExtension (h : IsDeligneTensorProduct k (Functor.curry.obj K))
    (he : IsRightExactBilinear k (curriedTensor E))
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hm : IsRightExactBilinear k (curriedTensor M))
    {G : C × D ⥤ Center M} [G.Braided] (hg : IsRightExactBilinear k (Functor.curry.obj G)) :
    ∃ (F : E ⥤ Center M) (_ : F.Braided) (i : K ⋙ F ≅ G),
      IsRightExactLinear k F ∧ i.hom.IsMonoidal := by
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  obtain ⟨F,hf,⟨i⟩⟩ := h.exists_centerExtension ab hm hg
  have d := h.isRexDense_curry
  have hc := isRightExactBilinear_center hm
  obtain ⟨m,hi⟩ := d.exists_monoidal (d.full_center ab hm) he hc hf i
  have : i.symm.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  let b := Functor.LaxBraided.ofNatIso i.symm
  exact ⟨F, { m with braided := d.braided_of_comp b.braided hc hf }, i, hf, hi⟩

end CatLib.TensorCategory.IsDeligneTensorProduct
