/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:23:11 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideRibbon
public import CatLib.Models.GradedVec.Twist.PointedRibbon

/-! # Normalizing ribbon dimensions on integral simple objects -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- A single ribbon realizes every integral simple dimension, even when
some of the other simple dimensions are irrational. -/
theorem IsWeaklyIntegralFusion.ribbon_integral_simples {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]
    (w : IsWeaklyIntegralFusion (C := C) k) :
    ∃ r : RibbonStructure C, ∀ (i : SimpleClass C) (n : ℕ),
      fusionFPDim k i.rep = n → ribbonTrace k r i.rep (𝟙 _) = n := by
  obtain ⟨r,K,f,a,b,d,h⟩ := w.exists_positive_ribbon
  refine ⟨r,fun i n hn => ?_⟩
  have eq : d i = n := b.injective (by rw [(h i).2,hn,map_natCast]; simp)
  rw [(h i).1,eq,map_natCast]

/-- On an invertible simple of ribbon dimension one, closing the
self-crossing recovers precisely the twist. -/
theorem RibbonStructure.self_braiding_of_dimension_one (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (r : RibbonStructure C)
    (i : SimpleClass C) (inv : IsTensorInvertible i.rep)
    (hd : ribbonTrace k r i.rep (𝟙 _) = 1) :
    (β_ i.rep i.rep).hom = twistScalar k r i • 𝟙 _ := by
  let := inv.isEquivalence_tensorLeft
  let : Simple (i.rep ⊗ i.rep) := simple_obj (tensorLeft i.rep) i.rep
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k (β_ i.rep i.rep).hom
  have dim : pivotalDimension k r.toBraidingTwist.toPivotal i.rep = 1 :=
    (ribbonTrace_id_eq_pivotalDimension k r i.rep).symm.trans hd
  have tw := pivotalTwist_of_self_braiding k r.toBraidingTwist.toPivotal i.rep dim a ha.symm
  change (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom) ≫ (drinfeldIso i.rep).inv =
    a • 𝟙 i.rep at tw
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,← twistScalar_smul_id k r i] at tw
  rw [← ha,smul_left_injective k (id_nonzero i.rep) tw]

end CatLib
