/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:54:35 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TranslationChange
public import CatLib.TensorCategory.Extension.BalancedTranslation

/-!
# The half-braiding of a balanced translation

Evaluating the left translation at the unit represents both translations.
A multiplicative natural isomorphism between them then gives a half-braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {H K : Type*} [Category* H] [Category* K] [MonoidalCategory H] [MonoidalCategory K]
    (d : (ofMonoidal H).BalancedMove) (D : (ofMonoidal K).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (D.l X Y)]
    [∀ X Y, IsIso (d.b X Y)] [∀ X Y, IsIso (D.b X Y)]
    {J : H} {J' : K} (v : d.L.obj (𝟙_ H) ≅ J) (v' : D.L.obj (𝟙_ K) ≅ J')
    (s : d.L ≅ d.R) (t : D.L ≅ D.R) (h : d.Contracts s) (k : D.Contracts t)

/-- The central structure of the representing object. -/
def half : HalfBraiding J where
  β x := (d.leftIso v x).symm ≪≫ s.app x ≪≫ d.rightIso v x
  naturality {x y} f := by
    apply (cancel_epi (d.leftIso v x).hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.app_hom,
      ← d.leftIso_natural_assoc,Iso.hom_inv_id_assoc,← d.rightIso_natural,Category.assoc,
      s.hom.naturality_assoc]
  monoidal x y := by
    apply (cancel_epi (d.leftIso v (x ⊗ y)).hom).mp
    apply (cancel_mono (α_ x y J).hom).mp
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Category.assoc,
      Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
    rw [h x y, middle,Category.assoc,Category.assoc,Category.assoc,Category.assoc,d.rightIso_tensor,
      ← d.leftIso_tensor v x y]
    simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc,← d.balance_tensor_assoc,whiskerLeft_hom_inv_assoc]

/-- Intertwining translation maps detects compatibility of the central structures. -/
theorem half_change_iff (F : H ⥤ K) [F.Monoidal] (e : J' ≅ F.obj J) (x : H) :
    μ F J x ≫ F.map (((d.half v s h).β x).hom) ≫ δ F x J ≫ F.obj x ◁ e.inv =
      e.inv ▷ F.obj x ≫ ((D.half v' t k).β (F.obj x)).hom ↔
    (d.changeLeft D v v' F e x).hom ≫ F.map (s.hom.app x) =
      t.hom.app (F.obj x) ≫ (d.changeRight D v v' F e x).hom := by
  rw [← cancel_epi ((D.leftIso v' (F.obj x)).hom ≫ e.hom ▷ F.obj x),
    ← cancel_mono (F.obj x ◁ e.hom ≫ μ F x J),
    ← cancel_mono (F.map (d.rightIso v x).hom)]
  simp only [half,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Category.assoc,
    whiskerLeft_inv_hom_assoc,δ_μ,Category.comp_id,hom_inv_whiskerRight_assoc,Iso.hom_inv_id_assoc,
    changeRight_eq,F.map_comp]
  rw [← d.changeLeft_eq_assoc D v v' F e x,← F.map_comp_assoc,Iso.hom_inv_id,F.map_id,
    Category.id_comp]

end CatLib.TensorReassociation.BalancedMove
