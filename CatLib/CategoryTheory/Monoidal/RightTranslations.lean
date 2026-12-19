/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:03:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Right module endofunctors of the regular category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {H : Type*} [Category* H] [MonoidalCategory H]
set_option backward.isDefEq.respectTransparency false

/-- Endofunctors commuting with tensoring on the right. The compatibility
with the unit follows by evaluating the associativity square at the unit. -/
structure RightTranslation (H : Type*) [Category* H] [MonoidalCategory H] where
  run : H ⥤ H
  σ (X Y : H) : run.obj (X ⊗ Y) ≅ run.obj X ⊗ Y
  natural {X X' Y Y' : H} (f : X ⟶ X') (g : Y ⟶ Y') :
    run.map (f ⊗ₘ g) ≫ (σ X' Y').hom = (σ X Y).hom ≫ (run.map f ⊗ₘ g)
  pentagon (X Y Z : H) :
    run.map (α_ X Y Z).inv ≫ (σ (X ⊗ Y) Z).hom ≫ (σ X Y).hom ▷ Z =
      (σ X (Y ⊗ Z)).hom ≫ (α_ (run.obj X) Y Z).inv

namespace RightTranslation
attribute [reassoc] natural pentagon
variable {A B C : RightTranslation H}

@[ext] structure Hom (A B : RightTranslation H) where
  app : A.run ⟶ B.run
  compat (X Y : H) :
    app.app (X ⊗ Y) ≫ (B.σ X Y).hom = (A.σ X Y).hom ≫ app.app X ▷ Y

attribute [reassoc] Hom.compat

instance : Category (RightTranslation H) where
  Hom := Hom
  id A := ⟨𝟙 A.run,by simp⟩
  comp a b := ⟨a.app ≫ b.app,by
    intro X Y
    simp only [NatTrans.comp_app,assoc,b.compat,a.compat_assoc,comp_whiskerRight]⟩
  id_comp a := Hom.ext (id_comp a.app)
  comp_id a := Hom.ext (comp_id a.app)
  assoc a b c := Hom.ext (assoc a.app b.app c.app)

@[ext] theorem ext {a b : A ⟶ B} (h : ∀ X, a.app.app X = b.app.app X) : a = b :=
  Hom.ext (NatTrans.ext (funext h))

def iso (e : A.run ≅ B.run)
    (p : ∀ X Y, e.hom.app (X ⊗ Y) ≫ (B.σ X Y).hom = (A.σ X Y).hom ≫ e.hom.app X ▷ Y) :
    A ≅ B where
  hom := ⟨e.hom,p⟩
  inv := ⟨e.inv,by
    intro X Y
    apply (cancel_epi (e.hom.app _)).mp
    rw [Iso.hom_inv_id_app_assoc,← assoc,p,assoc,← comp_whiskerRight,Iso.hom_inv_id_app,
      id_whiskerRight,comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

def identity (H : Type*) [Category* H] [MonoidalCategory H] : RightTranslation H where
  run := 𝟭 _
  σ _ _ := Iso.refl _
  natural _ _ := by simp
  pentagon _ _ _ := by simp

def mul (A B : RightTranslation H) : RightTranslation H where
  run := B.run ⋙ A.run
  σ X Y := A.run.mapIso (B.σ X Y) ≪≫ A.σ (B.run.obj X) Y
  natural f g := by
    simp only [Functor.comp_map,Functor.comp_obj,Iso.trans_hom,Functor.mapIso_hom]
    rw [← A.run.map_comp_assoc,B.natural,A.run.map_comp,assoc,A.natural,assoc]
  pentagon X Y Z := by
    have t := A.natural (B.σ X Y).hom (𝟙 Z)
    rw [tensorHom_id,tensorHom_id] at t
    simp only [Functor.comp_map,Functor.comp_obj,Iso.trans_hom,Functor.mapIso_hom,comp_whiskerRight,assoc]
    rw [← reassoc_of% t,← A.run.map_comp_assoc,← A.run.map_comp_assoc,assoc,B.pentagon,
      A.run.map_comp,assoc,A.pentagon]

def pre (A : RightTranslation H) (r : B ⟶ C) : mul A B ⟶ mul A C :=
  ⟨Functor.whiskerRight r.app A.run,by
    intro X Y
    have t := A.natural (r.app.app X) (𝟙 Y)
    rw [tensorHom_id,tensorHom_id] at t
    simp only [mul,Iso.trans_hom,Functor.whiskerRight_app,Functor.mapIso_hom,assoc]
    rw [← A.run.map_comp_assoc,r.compat,A.run.map_comp,assoc,t]⟩

def post (r : A ⟶ B) (C : RightTranslation H) : mul A C ⟶ mul B C :=
  ⟨Functor.whiskerLeft C.run r.app,by
    intro X Y
    simp only [mul,Iso.trans_hom,Functor.whiskerLeft_app,Functor.mapIso_hom,assoc]
    rw [← r.app.naturality_assoc,r.compat]⟩

def assocIso (A B C : RightTranslation H) : mul (mul A B) C ≅ mul A (mul B C) :=
  iso (Iso.refl _) (by
    intro X Y
    simp [mul])

def leftIso (A : RightTranslation H) : mul (identity H) A ≅ A :=
  iso (Iso.refl _) (by intro X Y; simp [mul,identity])

def rightIso (A : RightTranslation H) : mul A (identity H) ≅ A :=
  iso (Iso.refl _) (by intro X Y; simp [mul,identity])

instance : MonoidalCategory (RightTranslation H) where
  tensorObj := mul
  tensorUnit := identity H
  whiskerLeft A {_ _} f := pre A f
  whiskerRight := post
  associator := assocIso
  leftUnitor := leftIso
  rightUnitor := rightIso
  id_tensorHom_id A B := ext fun X => by
    change 𝟙 _ ≫ A.run.map (𝟙 _) = 𝟙 _
    simp
  tensorHom_comp_tensorHom {A B C D E F} f g u v := ext fun X => by
    change (f.app.app (D.run.obj X) ≫ B.run.map (g.app.app X)) ≫
        (u.app.app (E.run.obj X) ≫ C.run.map (v.app.app X)) =
      (f.app.app _ ≫ u.app.app _) ≫ C.run.map (g.app.app X ≫ v.app.app X)
    rw [assoc,u.app.naturality_assoc,Functor.map_comp,assoc]
  whiskerLeft_id A B := ext fun X => A.run.map_id _
  id_whiskerRight _ _ := ext fun _ => rfl
  associator_naturality {A U W B V T} f g h := ext fun X => by
    change ((f.app.app (U.run.obj (W.run.obj X)) ≫ B.run.map (g.app.app (W.run.obj X))) ≫ B.run.map (V.run.map (h.app.app X))) ≫ 𝟙 _ =
      𝟙 _ ≫ f.app.app (U.run.obj (W.run.obj X)) ≫ B.run.map (g.app.app (W.run.obj X) ≫ V.run.map (h.app.app X))
    rw [Functor.map_comp,id_comp,comp_id,assoc]
  leftUnitor_naturality f := ext fun X => by
    change f.app.app X ≫ 𝟙 _ = 𝟙 _ ≫ f.app.app X
    simp
  rightUnitor_naturality f := ext fun X => by
    change f.app.app X ≫ 𝟙 _ = 𝟙 _ ≫ f.app.app X
    simp
  pentagon A B C D := ext fun X => by
    change 𝟙 _ ≫ 𝟙 _ ≫ A.run.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp
  triangle A B := ext fun X => by
    change 𝟙 _ ≫ A.run.map (𝟙 _) = 𝟙 _
    simp

end RightTranslation

end CatLib
