/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRightComparison
public import CatLib.CategoryTheory.Monoidal.TensorLinkAdjunction
public import CatLib.CategoryTheory.Linear.ActionRelation

/-! # Comparing right tensor functors through a change of presentation -/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {U V : C ⥤ C} {U' V' : D ⥤ D} {X Y : C} {X' Y' : D}

def link (u : U ≅ tensorRight X) (u' : U' ≅ tensorRight X') (p : F ⋙ U' ≅ U ⋙ F) :
    TensorLink F X X' :=
  TensorLink.ofNatIso (Functor.isoWhiskerLeft F u'.symm ≪≫ p ≪≫ Functor.isoWhiskerRight u F)

theorem link_app (u : U ≅ tensorRight X) (u' : U' ≅ tensorRight X') (p : F ⋙ U' ≅ U ⋙ F)
    (T : C) : ((link u u' p).app T).hom =
      u'.inv.app (F.obj T) ≫ p.hom.app T ≫ F.map (u.hom.app T) := rfl

private theorem ext {P Q : TensorLink F X X'} (h : ∀ T, (P.app T).hom = (Q.app T).hom) :
    P = Q := by
  have e : P.app = Q.app := funext fun T => Iso.ext (h T)
  cases P; cases Q; congr

theorem link_unit (F : C ⥤ D) :
    link (unit C) (unit D) (ActionComparison.one F) = TensorLink.unit F := by
  apply ext
  intro T
  rw [link_app]
  change (ρ_ _).hom ≫ 𝟙 _ ≫ F.map (ρ_ T).inv = _
  rw [id_comp]
  rfl

theorem link_atom (p : F ⋙ tensorRight X' ≅ tensorRight X ⋙ F) :
    link (atom X) (atom X') p = TensorLink.ofNatIso p := by
  apply ext
  intro T
  rw [link_app]
  change 𝟙 _ ≫ p.hom.app T ≫ F.map (𝟙 _) = _
  erw [F.map_id,id_comp,comp_id]
  rfl

theorem prod_atom (X Y : C) :
    prod (atom X) (atom Y) = (tensorRightTensor X Y).symm := by
  apply Iso.ext
  ext T
  rw [prod_hom]
  change 𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ T X Y).hom = _
  erw [id_comp,id_whiskerRight,id_comp]
  rfl

theorem link_prod (p : F ⋙ tensorRight X' ≅ tensorRight X ⋙ F)
    (q : F ⋙ tensorRight Y' ≅ tensorRight Y ⋙ F) :
    link (prod (atom X) (atom Y)) (prod (atom X') (atom Y')) (ActionComparison.mul p q) =
      (TensorLink.ofNatIso p).mul (TensorLink.ofNatIso q) := by
  apply ext
  intro T
  rw [link_app,prod_atom,prod_atom]
  simp only [ActionComparison.mul,Iso.trans_hom,NatTrans.comp_app,assoc]
  rfl

theorem pairs (u : U ≅ tensorRight X) (u' : U' ≅ tensorRight X')
    (v : V ≅ tensorRight Y) (v' : V' ≅ tensorRight Y') (p : F ⋙ U' ≅ U ⋙ F)
    (q : F ⋙ V' ≅ V ⋙ F) (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ T, ActionComparison.At p q (transport u v f) (transport u' v' g) T) :
    (link u u' p).Pairs (link v v' q) f g := by
  intro T
  have w := h T
  unfold ActionComparison.At at w
  have e := w =≫ F.map (v.hom.app T)
  rw [assoc,assoc,← F.map_comp,square,F.map_comp,app,assoc,assoc] at e
  rw [link_app,link_app]
  apply (cancel_epi (u'.hom.app (F.obj T))).mp
  rw [assoc,assoc,Iso.hom_inv_id_app_assoc]
  exact e

end CatLib.TensorRightComparison
