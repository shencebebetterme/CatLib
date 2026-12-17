/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:26:45 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Modules
public import CatLib.FusionCategory.Center.TwistComponents

/-! # A negative twist in the centralizer

For a central object with trivial self-braiding, the twist of a central
induction containing its underlying object computes its pivotal dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter CentralCondensation PivotalDescent
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    (p : PivotalStructure D) (Z W : Center D)
    (cen : Centralizes Z W) (self : (W.2.β W.1).hom = 𝟙 _)
    (neg : p.iso.hom.app Z.1 = -centerDrinfeld Z)
include cen self neg

theorem dimension_component [Simple W.1] (u : Retract W.1 Z.1) :
    pivotalDimension ℂ p W.1 = -1 := by
  let L := W.1
  let i := u.i
  let q := u.r
  have iq : i ≫ q = 𝟙 L := u.retract
  have cross : i ▷ L ≫ (Z.2.β L).hom = L ◁ i := by
    apply (cancel_mono (W.2.β Z.1).hom).mp
    have c : (Z.2.β L).hom ≫ (W.2.β Z.1).hom = 𝟙 _ := congrArg Center.Hom.f cen
    rw [Category.assoc, c, Category.comp_id, W.2.naturality, self, Category.id_comp]
  have nat : q ≫ p.iso.hom.app L = p.iso.hom.app Z.1 ≫ (doubleDual D).map q :=
    p.iso.hom.naturality q
  have eq : -p.iso.hom.app L = i ≫ centerDrinfeld Z ≫ (doubleDual D).map q := by
    rw [← neg_inj, neg_neg, ← Preadditive.comp_neg, ← Preadditive.neg_comp, ← neg,
      ← nat, ← Category.assoc, iq, Category.id_comp]
  have tr : (ρ_ L).inv ≫ L ◁ (leftQuantumTrace (-p.iso.hom.app L)).asHom ≫ (ρ_ L).hom =
      𝟙 L := by
    rw [eq]
    change (ρ_ L).inv ≫ L ◁ (η_ L (Lᘁ : D) ≫
      (i ≫ centerDrinfeld Z ≫ (doubleDual D).map q) ▷ (Lᘁ : D) ≫
      ε_ (Lᘁ : D) ((Lᘁ : D)ᘁ : D)) ≫ (ρ_ L).hom = _
    rw [comp_whiskerRight i, Category.assoc, centerDrinfeld_evaluation_map,
      halfBraiding_component_closure Z i i cross q, iq]
  have scal : leftQuantumTrace (-p.iso.hom.app L) =
      algebraMap ℂ (End (𝟙_ D)) (-pivotalDimension ℂ p L) := by
    apply (TensorCategory.unitEndEquiv (k := ℂ) (C := D)).symm.injective
    change quantumDimensionLinear ℂ L (-p.iso.hom.app L) =
      (TensorCategory.unitEndEquiv (k := ℂ) (C := D)).symm
        (TensorCategory.unitEndEquiv (k := ℂ) (C := D) _)
    rw [AlgEquiv.symm_apply_apply, map_neg]
    rfl
  rw [scal, Algebra.algebraMap_eq_smul_one] at tr
  change (ρ_ L).inv ≫ L ◁ (-pivotalDimension ℂ p L • 𝟙 (𝟙_ D)) ≫ (ρ_ L).hom = 𝟙 L at tr
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.inv_hom_id] at tr
  have d := smul_left_injective ℂ (id_nonzero L) (tr.trans (one_smul ℂ _).symm)
  exact (neg_neg _).symm.trans (congrArg Neg.neg d)

end
end CatLib.ModularHeight
