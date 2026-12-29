/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:01 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleEnveloping
public import CatLib.TensorCategory.Center.DeligneComparison
public import CatLib.TensorCategory.Presentable.Central
public import CatLib.TensorCategory.Presentable.CentralFunctor

/-! # The center of the enveloping multifusion category

For a Deligne product of indecomposable multifusion categories the
exterior functor on centers is a braided Deligne product. For the
enveloping category the braiding on the right center is reversed.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalOpposite
open TensorCategory FusionCenter
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 3072
universe u v
variable {k : Type*} [Field k]

section
variable {C D P : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} P]
    [Preadditive C] [Preadditive D] [Preadditive P] [Linear k C] [Linear k D] [Linear k P]

/-- Transport the Deligne presentation along a natural isomorphism. -/
theorem TensorCategory.IsDeligneProduct.ofIso {F G : C × D ⥤ P}
    (h : IsDeligneProduct k F) (e : F ≅ G) : IsDeligneProduct k G := by
  let := h.hasFiniteBiproducts
  refine ⟨inferInstance, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨s,hs⟩ := h.exists_homEquiv X X' Y Y'
    refine ⟨s.trans (Linear.homCongr k (e.app (X,Y)) (e.app (X',Y'))), fun f g => ?_⟩
    rw [LinearEquiv.trans_apply,hs,Linear.homCongr_apply]
    simp [assoc, e.hom.naturality]
  · obtain ⟨n,A,B,b,⟨hb⟩,⟨i⟩⟩ := h.exists_biproduct Z
    let V := fun j => G.obj (A j,B j)
    exact ⟨n,A,B,biproduct.bicone V,⟨biproduct.isBilimit V⟩,
      ⟨biproduct.mapIso (fun j => e.symm.app (A j,B j)) ≪≫
        (biproduct.uniqueUpToIso _ hb).symm ≪≫ i⟩⟩
end

section
attribute [local instance] productBraiding centerRigid Abelian.hasFiniteBiproducts
variable [IsAlgClosed k] [CharZero k]
    {C D : Type*} {P : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} P]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k P]

/-- The exterior presentation computes the whole center, even when
the units of the two factors are decomposable. -/
theorem DeligneTensorProduct.isDeligneProduct_centerExterior
    (T : DeligneTensorProduct.{v,u} k C D P) [T.tensor.obj.Monoidal]
    (p : IsDeligneProduct k T.tensor.obj)
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D)) :
    IsDeligneProduct k T.centerExterior := by
  have np : ¬ IsZero (T.tensor.obj.obj (𝟙_ C, 𝟙_ D)) := by
    rw [IsZero.iff_id_eq_zero]
    exact p.id_ne_zero (mt (IsZero.iff_id_eq_zero _).mpr nc)
      (mt (IsZero.iff_id_eq_zero _).mpr nd)
  obtain ⟨_, hc'⟩ := fusion_center_of_indecomposable k hc ⟨_, nc⟩
  obtain ⟨_, hd'⟩ := fusion_center_of_indecomposable k hd ⟨_, nd⟩
  let := (fusion_center_of_indecomposable k (p.indecomposable hc hd) ⟨_, np⟩).1
  let := AdmitsFusion.ofExisting k (Center C)
  let := AdmitsFusion.ofExisting k (Center D)
  let := AdmitsFusion.ofExisting k (Center P)
  let L := Prod.sectL (Center C) (𝟙_ (Center D)) ⋙ T.centerExterior
  let R := Prod.sectR (𝟙_ (Center C)) (Center D) ⋙ T.centerExterior
  let : L.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.centerExteriorBilinear.property.1 _).1
  let : R.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.centerExteriorBilinear.property.2 _).1
  let : L.Linear k := (T.centerExteriorBilinear.property.1 _).2
  let : R.Linear k := (T.centerExteriorBilinear.property.2 _).2
  have hb : IsProdBraided T.centerExterior :=
    fun X X' Y Y' => Functor.LaxBraided.braided (F := T.centerExterior) (X, Y) (X', Y')
  exact (isDeligneProduct_of_FPdimCat_eq_mul k L R
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hc')
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hd')
    (PrTensorLemmas.centralize_sectL_sectR hb)
    (p.globalFPDim_center_mul k hc hd nc nd)).1.ofIso (prodSectIso T.centerExterior)

end

section
attribute [local instance] productBraiding centerRigid Abelian.hasFiniteBiproducts
  MultifusionCategory.reverseTensor
variable {C D : Type*} {E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,u} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]

/-- The canonical central pair of a presentation of the enveloping category. -/
abbrev DeligneTensorProduct.envelopingCenter : Center C × Center D ⥤ Center E :=
  (𝟭 (Center C)).prod (CenterOpposite.functor D) ⋙ T.centerExterior

theorem DeligneTensorProduct.envelopingCenter_braided :
    letI := reverseBraiding (Center D)
    IsProdBraided T.envelopingCenter := by
  let := reverseBraiding (Center D)
  let := CenterOpposite.braided (C := D)
  let : ((𝟭 (Center C)).prod (CenterOpposite.functor D)).Braided := {
    braided X Y := Prod.ext ((id_comp _).trans (comp_id _).symm)
      (Functor.LaxBraided.braided (F := CenterOpposite.functor D) X.2 Y.2) }
  exact fun X X' Y Y' =>
    Functor.LaxBraided.braided (F := T.envelopingCenter) (X,Y) (X',Y')

variable [IsAlgClosed k] [CharZero k]

theorem DeligneTensorProduct.isDeligneProduct_envelopingCenter
    (p : IsDeligneProduct k T.tensor.obj)
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D)) :
    IsDeligneProduct k T.envelopingCenter := by
  have n : ¬ IsZero (𝟙_ Dᴹᵒᵖ) := fun h => nd ((unmopFunctor D).map_isZero h)
  let : (CenterOpposite.functor D).Additive := ⟨fun {_ _ _ _} => Center.ext _ _ rfl⟩
  exact (T.isDeligneProduct_centerExterior p hc hd.reverse nc n).prod_comp k
    (𝟭 (Center C)) (CenterOpposite.functor D)

end
end CatLib
