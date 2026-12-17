/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:25:26 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.Models.GradedVec.Twist.PointedRibbon

/-! # Positive ribbons and the self-crossing of a dimension-one simple -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter.PositiveRibbon

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}
    (pos : PositiveRibbon r) (i : SimpleClass C) (hd : fusionFPDim ℂ i.rep = 1)
    (ht : r.θ.hom.app i.rep = 𝟙 _)
include pos hd ht

/-- On a dimension-one simple with trivial twist, the Drinfeld map
has quantum dimension one. -/
theorem drinfeld_eq_one : quantumDimension ℂ (drinfeldIso i.rep).hom = 1 := by
  have h := pos i
  change quantumDimension ℂ (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom) =
    (fusionFPDim ℂ i.rep : ℂ) at h
  simpa only [ht, Functor.id_obj, Category.id_comp, hd, Complex.ofReal_one] using h

omit ht in
/-- On a dimension-one simple the self-braiding scalar is the twist. -/
theorem self_braiding_eq_twist :
    (β_ i.rep i.rep).hom = twistScalar ℂ r i • 𝟙 _ := by
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [hd, one_pow])
  let := inv.isEquivalence_tensorLeft
  let : Simple (i.rep ⊗ i.rep) := simple_obj (tensorLeft i.rep) i.rep
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ (β_ i.rep i.rep).hom
  have dim : pivotalDimension ℂ r.toBraidingTwist.toPivotal i.rep = 1 :=
    (pos i).trans (by rw [hd, Complex.ofReal_one])
  have tw := pivotalTwist_of_self_braiding ℂ r.toBraidingTwist.toPivotal i.rep dim a ha.symm
  change (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom) ≫ (drinfeldIso i.rep).inv =
    a • 𝟙 i.rep at tw
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← twistScalar_smul_id ℂ r i] at tw
  have eq := smul_left_injective ℂ (id_nonzero i.rep) tw
  rw [← ha, eq]

/-- A dimension-one simple with trivial twist has trivial self-braiding. -/
theorem self_braiding_eq_id : (β_ i.rep i.rep).hom = 𝟙 _ := by
  have eq : twistScalar ℂ r i = 1 := smul_left_injective ℂ (id_nonzero i.rep)
    ((twistScalar_smul_id ℂ r i).trans (ht.trans (one_smul ℂ (𝟙 i.rep)).symm))
  rw [pos.self_braiding_eq_twist i hd, eq, one_smul]

end FusionCenter.PositiveRibbon
end CatLib
