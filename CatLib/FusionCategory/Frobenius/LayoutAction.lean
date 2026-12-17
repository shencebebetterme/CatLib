/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:15:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ListPartition
public import CatLib.FusionCategory.Frobenius.OperatorFamily

/-! # Comparing a twist of grouped objects with a colored interval operator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}


open Sphere Cuts
variable (r : ℕ)

def column (f : X ⟶ X) : Module.End ℂ (𝟙_ C ⟶ X) where
  toFun v := v ≫ f
  map_add' _ _ := Preadditive.add_comp ..
  map_smul' _ _ := Linear.smul_comp ..

namespace Layout
variable (L : Layout F X) [IsIso L.map] {w : Fin L.size → I}
    (a : GroupOn L.size) (ha : w ∘ endpointPerm _ a = L.colors)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)

def arrange : (𝟙_ C ⟶ X) ≃ₗ[ℂ] (𝟙_ C ⟶ word F w) :=
  let := block_isIso F _ _ a ha
  Linear.homCongr ℂ (Iso.refl _) (asIso L.map ≪≫ asIso (block F L.colors w a))

theorem arrange_apply (v : 𝟙_ C ⟶ X) :
    L.arrange a ha v = v ≫ L.map ≫ block F L.colors w a := by
  simp only [arrange,Linear.homCongr_apply,Iso.refl_inv,Category.id_comp,Iso.trans_hom,
    asIso_hom]

include act in
theorem interval_action {f : X ⟶ X} (h : L.Acts i d f) (v : 𝟙_ C ⟶ X) :
    σ (loop r w a i (i+d)) (L.arrange a ha v) = L.arrange a ha (v ≫ f) := by
  let b := between L.size i (i+d)
  have hb : b.val = twist (strand L.size) i d := by
    by_cases hd : d = 0
    · subst d
      simp [b,between,twist]
    rw [show b.val = _ from between_val (by omega) h.1,Nat.add_sub_cancel_left]
  have pure : L.colors ∘ endpointPerm _ b.val = L.colors := by
    rw [show endpointPerm _ b.val = 1 from b.property]; rfl
  let g : stabilizer w := ⟨a*b.val*a⁻¹,
    pure_le_stabilizer w ((inferInstance : (endpointPerm L.size).ker.Normal).conj_mem _
      b.property a)⟩
  change σ (projection r _ g) _ = _
  rw [act,arrange_apply,arrange_apply,coloredMove_eq_block]
  have eq : block F L.colors w a ≫ block F w w g.val =
      block F L.colors L.colors b.val ≫ block F L.colors w a := by
    rw [← block_mul F _ _ _ _ _ ha,← block_mul F _ _ _ _ _ pure]
    change block F L.colors w (a * b.val * a⁻¹ * a) = _
    rw [inv_mul_cancel_right]
  rw [Category.assoc,Category.assoc,eq,hb,← Category.assoc L.map,h.2,Category.assoc,Category.assoc]

include act in
theorem dual_interval {f : X ⟶ X} (h : L.Acts i d f) (v : Module.Dual ℂ (𝟙_ C ⟶ word F w)) :
    (L.arrange a ha).dualMap (σ.dual (loop r w a i (i+d))⁻¹ v) =
      (column f).dualMap ((L.arrange a ha).dualMap v) := by
  ext x
  change v (σ (loop r w a i (i+d))⁻¹⁻¹ (L.arrange a ha x)) = v (L.arrange a ha (x ≫ f))
  rw [inv_inv,interval_action r L a ha σ act h]

end Layout
end CatLib.Frobenius.Disk
