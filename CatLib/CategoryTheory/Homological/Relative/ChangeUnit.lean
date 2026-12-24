/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:03:28 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ChangePair

/-! # The adjunction formula after changing the presentation
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {U : C ⥤ D} {V : E ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
  (F : C ⥤ E) (e : F ⋙ V ≅ U)

namespace Bar

variable [F.IsEquivalence]

theorem transported_unit (X : D) :
    (transportedAdjunction a F e).unit.app X =
      a.unit.app X ≫ e.inv.app (L.obj X) := by
  simp only [transportedAdjunction, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Adjunction.comp_unit_app, Functor.whiskerLeft_app, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.whiskerRight_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.assoc]
  have tri : F.map (F.asEquivalence.toAdjunction.unit.app (L.obj X)) ≫
      F.asEquivalence.counitIso.hom.app ((L ⋙ F).obj X) = 𝟙 _ :=
    F.asEquivalence.toAdjunction.left_triangle_components _
  erw [e.inv.naturality_assoc, Functor.comp_map, ← V.map_comp_assoc, tri, V.map_id,
    id_comp, comp_id]

end Bar

end CatLib
