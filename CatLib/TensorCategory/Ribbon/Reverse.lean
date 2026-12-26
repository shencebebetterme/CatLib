/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.TensorCategory.Ribbon.Basic

/-! # Reverse braiding and the inverse twist

Inverting a balancing gives a balancing for the reverse braiding.
Dual compatibility is preserved by inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Reversing the braiding inverts the twist. -/
def BraidingTwist.reverse (t : BraidingTwist C) : @BraidingTwist C _ _ (reverseBraiding C) :=
  @BraidingTwist.mk C _ _ (reverseBraiding C) t.θ.symm (by
    intro X Y
    change t.θ.inv.app (X ⊗ Y) = (doubleBraiding X Y).inv ≫ (t.θ.inv.app X ⊗ₘ t.θ.inv.app Y)
    apply (cancel_epi (t.θ.hom.app (X ⊗ Y))).mp
    have hn := t.θ.hom.naturality (doubleBraiding X Y).inv
    simp only [Functor.id_map, Functor.id_obj] at hn
    rw [Iso.hom_inv_id_app, ← Category.assoc, ← hn]
    simp only [Functor.id_obj, t.tensor, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app, tensorHom_id, id_whiskerRight])

/-- Reversing all crossings inverts the ribbon twist. -/
def RibbonStructure.reverse {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (r : RibbonStructure C) : @RibbonStructure C _ _ (reverseBraiding C) _ :=
  @RibbonStructure.mk C _ _ (reverseBraiding C) _
  r.toBraidingTwist.reverse (by
    intro X
    change rightAdjointMate (r.θ.inv.app X) = r.θ.inv.app (Xᘁ)
    apply (cancel_mono (r.θ.hom.app (Xᘁ))).mp
    erw [Iso.inv_hom_id_app,← r.ribbon,← comp_rightAdjointMate,
      Iso.hom_inv_id_app,rightAdjointMate_id]
    rfl)

/-- Every scalar twist inverts under reversal, including on nonsimple objects. -/
theorem RibbonStructure.reverse_smul {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [RigidCategory C] (r : RibbonStructure C) {V : C} {a : k}
    (ha : r.θ.hom.app V = a • 𝟙 V) (nz : a ≠ 0) :
    (let s := r.reverse; letI := reverseBraiding C; s.θ.hom.app V) = a⁻¹ • 𝟙 V := by
  change r.θ.inv.app V = _
  apply (cancel_epi (r.θ.hom.app V)).mp
  erw [Iso.hom_inv_id_app, ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_inv_smul₀ nz]
  rfl

end CatLib
