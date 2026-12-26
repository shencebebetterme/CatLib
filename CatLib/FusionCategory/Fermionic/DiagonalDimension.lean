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

/-- On the first slice, induction along the full diagonal preserves Hom dimensions.
In fact the second factor kills all summands except the tensor unit. -/
theorem block_induction_finrank {A : Z.C} (e : A ≅ ⨁ block i j p) (V W : X.C) :
    Module.finrank ℂ (p.F.obj V ⟶ p.F.obj W ⊗ A) = Module.finrank ℂ (V ⟶ W) := by
  let := SimpleClass.fintype ℂ Z.C
  let := SimpleClass.fintype ℂ X.C
  let u := fusionUnitClass (C := B.C) ℂ
  let L := tensorLeft (p.F.obj W)
  have := preservesLargeFiniteBiproduct L (block i j p)
  let m := L.mapIso e ≪≫ L.mapBiproduct (block i j p)
  let t := (ρ_ (p.F.obj V)).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso p.G)
  have rank (a : SimpleClass B.C) :
      Module.finrank ℂ ((L.obj ∘ block i j p) a ⟶ p.F.obj V) =
        Module.finrank ℂ (W ⊗ i.F.obj a.rep ⟶ V) * (if a = u then 1 else 0) := by
    let r := (α_ (p.F.obj W) (p.F.obj (i.F.obj a.rep))
      (p.G.obj (j.F.obj (fusionDualClass ℂ a).rep))).symm ≪≫
      whiskerRightIso (Functor.Monoidal.μIso p.F W (i.F.obj a.rep)) _
    have eq : fusionDualClass ℂ a = u ↔ a = u :=
      ⟨fun h => (fusionDualClass_involutive ℂ).injective
        (h.trans (fusionDualClass_unit ℂ).symm), fun h => (congrArg (fusionDualClass ℂ) h).trans (fusionDualClass_unit ℂ)⟩
    refine (Linear.homCongr ℂ r t).finrank_eq.trans ?_
    rw [p.hom_finrank, unit_rank j]
    change _ * (if fusionDualClass ℂ a = u then 1 else 0) = _
    rw [eq]
  refine (hom_finrank_symmetric ℂ _ _).trans
    (((Linear.homCongr ℂ m (Iso.refl _)).trans (biproductHomLinearEquiv ℂ _ _)).finrank_eq.trans ?_)
  rw [Module.finrank_pi_fintype, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · let l := i.F.mapIso (fusionUnitClassRepIso ℂ) ≪≫ (Functor.Monoidal.εIso i.F).symm
    rw [rank, ite_eq_left rfl, mul_one, (Linear.homCongr ℂ
      (whiskerLeftIso W l ≪≫ ρ_ W) (Iso.refl V)).finrank_eq, hom_finrank_symmetric ℂ W V]
  · intro a _ h
    rw [rank, ite_eq_right h, mul_zero]

theorem block_connected : Module.finrank ℂ (𝟙_ Z.C ⟶ ⨁ block i j p) = 1 := by
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  let e := Functor.Monoidal.εIso p.F
  let d := (λ_ (⨁ block i j p)).symm ≪≫ whiskerRightIso e _
  exact (Linear.homCongr ℂ e d).finrank_eq.trans
    ((block_induction_finrank i j p (Iso.refl _) _ _).trans
      (finrank_endomorphism_simple_eq_one ℂ (𝟙_ X.C)))

end CatLib.Fermionic
