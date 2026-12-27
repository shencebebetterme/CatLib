/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:39:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardModuleProduct
public import CatLib.FusionCategory.Center.PositiveExtension

/-! # Relative Picard products over a braided fusion category

The positive section alone prescribes the relation between the two lineators.
Extending a comparison from that section produces an actual balanced product
for every pair of invertible modules, including over a degenerate braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
  (M N : PicardModule k C)
local notation "P" => Center.ofBraided C
local notation "L" => M.product N

/-- Correct the central comparison of a product while preserving its underlying
three modules. -/
theorem exists_positiveProduct :
    ∃ V : BimoduleTensorProduct.{u,max z u} k C C C
      M.fusionBimodule.carrier N.fusionBimodule.carrier (L).fusionBimodule.carrier,
      IsModuleProduct.{u,z} V := by
  obtain ⟨p,hp⟩ := exists_normalizedPositiveSection.{u,z} k C
  let t (Q : PicardModule k C) : P ⋙ Q.centralTransport ≅ P :=
    ((P) ⋙ Q.centralTransport).leftUnitor.symm ≪≫ p.iso Q
  let ht (Q : PicardModule k C) : (t Q).hom.IsMonoidal :=
    inferInstanceAs (((P) ⋙ Q.centralTransport).leftUnitor.inv ≫ (p.iso Q).hom).IsMonoidal
  let a : P ⋙ M.centralTransport ⋙ N.centralTransport ≅ P ⋙ (L).centralTransport :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (t M) N.centralTransport ≪≫
      t N ≪≫ (t L).symm
  have : a.hom.IsMonoidal := by
    simp only [a, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  obtain ⟨v, hv, ha⟩ := exists_iso_of_positive (productComparison.{u,z} M N) a
  obtain ⟨V, r⟩ := (M.productTensor N).exists_realizing_product M.translation N.translation
    (L).translation v (hasInverse.{u,z} _)
  refine ⟨V, (isModuleProduct_iff_of_realizes.{u,z} p hp r).mpr fun X => ?_⟩
  have h (Q : PicardModule k C) : (p.iso Q).hom.app X = (t Q).hom.app X :=
    (Category.id_comp _).symm
  rw [ha, h, h, h]
  simp only [a, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- A universal pairing compatible with the induced right actions. -/
def positiveProduct : BimoduleTensorProduct.{u,max z u} k C C C
    M.fusionBimodule.carrier N.fusionBimodule.carrier (L).fusionBimodule.carrier :=
  (exists_positiveProduct.{u,z} M N).choose

theorem positiveProduct_isModuleProduct :
    IsModuleProduct.{u,z} (positiveProduct.{u,z} M N) :=
  (exists_positiveProduct.{u,z} M N).choose_spec

end CatLib.PicardModule
