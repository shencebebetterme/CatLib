/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:30:43 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.DiagonalImage
public import CatLib.FusionCategory.Dimension.FiniteSum

/-! # Connectedness and dimension of the diagonal in two extensions -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

variable [Fintype (SimpleClass B.C)]
    (i : LinearBraidedEmbedding ℂ B.C X.C) (j : LinearBraidedEmbedding ℂ B.reverse.C Y.C)
    (p : Witt.Product X Y Z)

open Functor.LaxMonoidal in
def reversed (l : LinearBraidedEmbedding ℂ B.C Y.C) :
    LinearBraidedEmbedding ℂ B.reverse.C Y.reverse.C := by
  let F := l.F
  have w (V W : B.C) : μ F V W ≫ F.map (β_ W V).inv =
      (β_ (F.obj W) (F.obj V)).inv ≫ μ F W V := by
    apply (cancel_mono (F.map (β_ W V).hom)).mp
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      Category.assoc, Functor.LaxBraided.braided, Iso.inv_hom_id_assoc]
  let m : F.Monoidal := inferInstanceAs l.F.Monoidal
  exact { F := F, ff := l.ff, braided := { m with braided := w }, additive := l.additive, linear := l.linear }

/-- The underlying object of the diagonal algebra. -/
def block (a : SimpleClass B.C) : Z.C :=
  p.F.obj (i.F.obj a.rep) ⊗ p.G.obj (j.F.obj (fusionDualClass ℂ a).rep)

private theorem image_dim {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] (V : C) :
    fusionFPDim ℂ (F.obj V) = fusionFPDim ℂ V :=
  fusionFPDim_map ℂ F (fun _ _ => (Functor.Monoidal.μIso F _ _).symm)
    (Functor.Monoidal.εIso F).symm V

theorem block_sum : fusionFPDim ℂ (⨁ block i j p) = fusionGlobalFPDim (C := B.C) ℂ := by
  rw [fusionFPDim_biproduct, fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass B.C))]
  refine Finset.sum_congr rfl fun a _ => ?_
  let e := @SimpleClass.repOfIso _ _ _ (a.repᘁ) (simple_rightDual ℂ a.rep)
  have dual : fusionFPDim ℂ (fusionDualClass ℂ a).rep = fusionFPDim ℂ a.rep :=
    (fusionFPDim_iso ℂ e).trans (fusionFPDim_dual_rep ℂ a)
  rw [block, fusionFPDim_tensor, image_dim p.F, image_dim p.G, image_dim i.F, image_dim j.F]
  exact (congrArg (fusionFPDim ℂ a.rep * ·) dual).trans (sq _).symm

private theorem unit_rank {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    (l : LinearBraidedEmbedding ℂ C D) (a : SimpleClass C) :
    Module.finrank ℂ (l.F.obj a.rep ⟶ 𝟙_ D) = if a = fusionUnitClass ℂ then 1 else 0 := by
  let e := l.F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso l.F).symm
  let f := LinearEquiv.ofBijective (l.F.mapLinearMap ℂ) (l.ff.map_bijective a.rep (fusionUnitClass ℂ).rep)
  rw [(Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq, ← f.finrank_eq, simpleClass_hom_finrank]

theorem block_connected : Module.finrank ℂ (𝟙_ Z.C ⟶ ⨁ block i j p) = 1 := by
  let := SimpleClass.fintype ℂ Z.C
  let u := fusionUnitClass (C := B.C) ℂ
  have unit : fusionDualClass ℂ u = u := by
    apply (simpleFusionMatrix_linearIndependent ℂ).injective
    rw [simpleFusionMatrix_dual, simpleFusionMatrix_unit, Matrix.transpose_one]
  let e := (λ_ (𝟙_ Z.C)).symm ≪≫ (Functor.Monoidal.εIso p.F ⊗ᵢ Functor.Monoidal.εIso p.G)
  rw [hom_finrank_symmetric, (biproductHomLinearEquiv ℂ _ _).finrank_eq, Module.finrank_pi_fintype]
  have h (a : SimpleClass B.C) :
      Module.finrank ℂ (block i j p a ⟶ 𝟙_ Z.C) = if a = u then 1 else 0 := by
    rw [(Linear.homCongr ℂ (Iso.refl _) e).finrank_eq, block, p.hom_finrank,
      unit_rank i, unit_rank j]
    change (if a = u then 1 else 0) * (if fusionDualClass ℂ a = u then 1 else 0) = _
    by_cases ha : a = u <;> simp [ha,unit]
  simp [h]

end CatLib.Fermionic
