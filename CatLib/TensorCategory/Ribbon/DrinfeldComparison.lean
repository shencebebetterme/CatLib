/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:43:49 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonPivotal
import CatLib.FusionCategory.Center.Trace

/-! # The inverse Drinfeld comparison

Bakalov–Kirillov Lemma 2.2.2 writes ψ for the map *from* the double dual.
The identities below include the structural maps hidden by the book's
strict notation. The unit and tensor identities apply to any balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The comparison of a tensor product is the tensor of the comparisons
followed by the monodromy, after identifying the double duals. -/
theorem drinfeldIso_inv_tensor (X Y : C) :
    (doubleDualTensor X Y).hom ≫ (drinfeldIso (X ⊗ Y)).inv =
      ((drinfeldIso X).inv ⊗ₘ (drinfeldIso Y).inv) ≫ (doubleBraiding X Y).hom := by
  apply (cancel_mono (drinfeldIso (X ⊗ Y)).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    drinfeldIso_tensor, ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    Iso.inv_hom_id, id_tensorHom_id]
  exact (Category.id_comp (doubleDualTensor X Y).hom).symm

/-- The pivotal comparison followed by ψ recovers the original twist. -/
theorem BraidingTwist.pivot_comp_drinfeld_inv (t : BraidingTwist C) (X : C) :
    t.toPivotal.iso.hom.app X ≫ (drinfeldNatIso C).inv.app X = t.θ.hom.app X := by
  change (t.θ.hom.app X ≫ (drinfeldIso X).hom) ≫ (drinfeldIso X).inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- In a balanced rigid category ψ is the identity on the unit after
transport along the unit comparison. -/
theorem BraidingTwist.drinfeldIso_inv_unit (t : BraidingTwist C) :
    (doubleDualUnit (C := C)).hom ≫ (drinfeldNatIso C).inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [← pivotal_unit_component t.toPivotal, t.pivot_comp_drinfeld_inv, twist_tensorUnit]
  rfl

/-- Duality for ψ in a ribbon category. In composition order the first
factor is the inverse pivot on the dual, the last is the mate of the pivot. -/
theorem RibbonStructure.drinfeldIso_inv_dual (r : RibbonStructure C) (X : C) :
    let p := r.toBraidingTwist.toPivotal
    (drinfeldNatIso C).inv.app (Xᘁ : C) =
      p.iso.inv.app (Xᘁ : C) ≫ rightAdjointMate ((drinfeldNatIso C).inv.app X) ≫
        rightAdjointMate (p.iso.hom.app X) := by
  dsimp only
  rw [← comp_rightAdjointMate, r.toBraidingTwist.pivot_comp_drinfeld_inv, r.ribbon,
    ← r.toBraidingTwist.pivot_comp_drinfeld_inv (Xᘁ : C), ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

/-- The closed identity strand is insensitive to reversing its orientation. -/
theorem RibbonStructure.trace_id_dual (r : RibbonStructure C) (X : C) :
    r.trace (𝟙 (Xᘁ : C)) = r.trace (𝟙 X) := by
  rw [← rightAdjointMate_id, r.trace_mate]

end CatLib
