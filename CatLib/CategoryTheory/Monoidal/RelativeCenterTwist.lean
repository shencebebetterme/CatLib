/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:43:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeProductDifference
public import CatLib.CategoryTheory.Monoidal.RelativeCenterSupported
public import CatLib.FusionCategory.Center.IdentityAutBasic

/-! # Tensor automorphisms acting on relative half-braidings -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHalfBraiding
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
    {X Y : C}

def twist (b : RelativeHalfBraiding P.ι X) (s : TensorIdentityAut P.FullSubcategory) :
    RelativeHalfBraiding P.ι X where
  β V := whiskerLeftIso X (P.ι.mapIso (s.val.asIso.app V)) ≪≫ b.β V
  naturality {V W} f := by
    change X ◁ P.ι.map f ≫ X ◁ P.ι.map (s.app W) ≫ (b.β W).hom =
      (X ◁ P.ι.map (s.app V) ≫ (b.β V).hom) ≫ _
    rw [← whiskerLeft_comp_assoc,← Functor.map_comp,s.naturality,Functor.map_comp,
      whiskerLeft_comp,assoc,b.naturality,assoc]
  monoidal V W := by
    change X ◁ 𝟙 _ ≫ X ◁ P.ι.map (s.app (V ⊗ W)) ≫ (b.β (V ⊗ W)).hom =
      _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ X
    rw [whiskerLeft_id,id_comp,id_whiskerRight,comp_id,s.app_tensor]
    have h : (b.β (V ⊗ W)).hom = _ := RelativeCenter.inclusion_hexagon ⟨X,b⟩ V W
    rw [h]
    exact TensorIdentityAut.cross_tensor (P.ι.map (s.app V)) (P.ι.map (s.app W))
      (b.β V).hom (b.β W).hom

theorem twist_hom (b : RelativeHalfBraiding P.ι X) (s : TensorIdentityAut P.FullSubcategory)
    (V : P.FullSubcategory) :
    (b.β V).hom ≫ P.ι.map (s.app V) ▷ X = ((b.twist s).β V).hom :=
  (b.naturality (s.app V)).symm

def liftHalf {V : P.FullSubcategory} (b : HalfBraiding V) :
    RelativeHalfBraiding P.ι V.obj where
  β W := P.ι.mapIso (b.β W)
  naturality f := congrArg (fun g => g.hom) (b.naturality f)
  monoidal W T := by
    change V.obj ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ V.obj
    rw [whiskerLeft_id,id_comp,id_whiskerRight,comp_id]
    exact congrArg (fun g => g.hom) (b.monoidal W T)

section
variable {D : Type*} [Category* D] [MonoidalCategory D] {F : D ⥤ C} [F.Monoidal]
    {Z W : C}

theorem intertwine_change
    {a a' : RelativeHalfBraiding F X} {b b' : RelativeHalfBraiding F Y}
    {c c' : RelativeHalfBraiding F Z} {d d' : RelativeHalfBraiding F W}
    (V : D) (p q r s : V ⟶ V) (e : X ⊗ Y ⟶ Z ⊗ W)
    (h : e ▷ F.obj V ≫ ((c.tensor d).β V).hom = ((a.tensor b).β V).hom ≫ F.obj V ◁ e)
    (ha : (a.β V).hom ≫ F.map p ▷ X = (a'.β V).hom)
    (hb : (b.β V).hom ≫ F.map q ▷ Y = (b'.β V).hom)
    (hc : (c.β V).hom ≫ F.map r ▷ Z = (c'.β V).hom)
    (hd : (d.β V).hom ≫ F.map s ▷ W = (d'.β V).hom)
    (he : q ≫ p = s ≫ r) :
    e ▷ F.obj V ≫ ((c'.tensor d').β V).hom = ((a'.tensor b').β V).hom ≫ F.obj V ◁ e := by
  rw [tensor_change c c' d d' V r s hc hd,tensor_change a a' b b' V p q ha hb,he,
    ← assoc,h,assoc,assoc,whisker_exchange]

theorem unchanged (a : RelativeHalfBraiding F X) (V : D) :
    (a.β V).hom ≫ F.map (𝟙 V) ▷ X = (a.β V).hom := by simp

end

end CatLib.RelativeHalfBraiding
