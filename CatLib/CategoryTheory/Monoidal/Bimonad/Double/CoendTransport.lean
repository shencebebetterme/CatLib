/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:35:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal

/-! # Transport of the ordinary coend along a tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Universal
open CategoryTheory Category MonoidalCategory Functor Functor.Monoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.IsEquivalence]

def along (q : Universal (𝟭 D) (𝟭 D)) : Universal F F where
  obj := q.obj
  part := whiskerLeft F q.part
  bij X := by
    let w := (whiskeringLeft C D D).obj F
    let e := (q.equiv X).trans (FullyFaithful.ofFullyFaithful w).homEquiv
    suffices Family.post (whiskerLeft F q.part : Family F F q.obj) (N := X) = e by
      rw [this]
      exact e.bijective
    rfl

variable [F.Monoidal]

def tensorIso (X : C) : tensorRight X ⋙ F ≅ F ⋙ tensorRight (F.obj X) :=
  NatIso.ofComponents (fun Y => (μIso F Y X).symm) (fun f => (δ_natural_left F f X).symm)

def translate (X : C) : Family (𝟭 C) (𝟭 C) X ≃ Family F F (F.obj X) :=
  let w := (whiskeringRight C C D).obj F
  (FullyFaithful.homEquiv (X := 𝟭 C) (Y := tensorRight X)
    (FullyFaithful.ofFullyFaithful w)).trans (tensorIso F X).homToEquiv

theorem translate_app (X : C) (p : Family (𝟭 C) (𝟭 C) X) (U : C) :
    (translate F X p).app U = F.map (p.app U) ≫ δ F U X := rfl

theorem translate_post {X Y : C} (p : Family (𝟭 C) (𝟭 C) X) (f : X ⟶ Y) :
    translate F Y (p.post f) = (translate F X p).post (F.map f) := by
  apply NatTrans.ext
  funext U
  rw [translate_app,Family.post_app,Family.post_app,translate_app,F.map_comp,assoc,assoc,
    δ_natural_right]
  rfl

def transport (q : Universal (𝟭 D) (𝟭 D)) : Universal (𝟭 C) (𝟭 C) where
  obj := F.objPreimage q.obj
  part := (translate F _).symm ((along F q).part.post (F.objObjPreimageIso q.obj).inv)
  bij X := by
    let i := F.objObjPreimageIso q.obj
    let p := (translate F _).symm ((along F q).part.post i.inv)
    let e := (((FullyFaithful.ofFullyFaithful F).homEquiv (X := F.objPreimage q.obj)
      (Y := X)).trans i.homFromEquiv).trans ((along F q).equiv (F.obj X))
    suffices p.post (N := X) = e.trans (translate F X).symm by
      rw [this]
      exact Equiv.bijective _
    funext f
    apply (translate F X).injective
    change translate F X (p.post f) = translate F X ((translate F X).symm (e f))
    rw [Equiv.apply_symm_apply,translate_post]
    dsimp only [p]
    rw [Equiv.apply_symm_apply,Family.post_comp]
    rfl

def transportIso (q : Universal (𝟭 D) (𝟭 D)) :
    F.obj (transport F q).obj ≅ q.obj := F.objObjPreimageIso q.obj

theorem transport_app (q : Universal (𝟭 D) (𝟭 D)) (X : C) :
    F.map ((transport F q).part.app X) ≫ δ F X (transport F q).obj ≫
      F.obj X ◁ (transportIso F q).hom = q.part.app (F.obj X) := by
  rw [← assoc,← translate_app]
  change (translate F _ ((translate F _).symm
    ((along F q).part.post (transportIso F q).inv))).app X ≫ _ = _
  rw [Equiv.apply_symm_apply,Family.post_app,assoc,← MonoidalCategory.whiskerLeft_comp,Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]
  exact comp_id _

end CatLib.HopfDouble.Universal
