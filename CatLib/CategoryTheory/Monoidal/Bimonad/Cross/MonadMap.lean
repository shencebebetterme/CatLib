/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:10:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Mate

/-! # Monad morphisms from triangles of right adjoints -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D E : Type*} [Category.{v} D] [Category.{v} E]
    {F : C ⥤ D} {U : D ⥤ C} {G : C ⥤ E} {V : E ⥤ C}
    (a : F ⊣ U) (b : G ⊣ V) (K : D ⥤ E) (i : U ≅ K ⋙ V)

def transform (X : C) : V.obj (G.obj X) ⟶ U.obj (F.obj X) :=
  V.map (mate a b K i X) ≫ i.inv.app (F.obj X)

@[reassoc] theorem transform_hom (X : C) :
    transform a b K i X ≫ i.hom.app (F.obj X) = V.map (mate a b K i X) := by
  erw [transform,assoc,i.inv_hom_id_app,comp_id]

@[reassoc] theorem transform_action (M : D) :
    transform a b K i (U.obj M) ≫ U.map (a.counit.app M) ≫ i.hom.app M =
      V.map (G.map (i.hom.app M) ≫ b.counit.app (K.obj M)) := by
  erw [i.hom.naturality,transform_hom_assoc,Functor.comp_map,← V.map_comp,mate_counit]

theorem transform_mul (X : C) :
    V.map (b.counit.app (G.obj X)) ≫ transform a b K i X =
      (V.map (G.map (transform a b K i X)) ≫ transform a b K i (U.obj (F.obj X))) ≫
        U.map (a.counit.app (F.obj X)) := by
  erw [← cancel_mono (i.hom.app (F.obj X)),assoc,transform_hom,assoc,assoc,
    transform_action,← V.map_comp,← V.map_comp,← G.map_comp_assoc,transform_hom,
    b.counit_naturality]

def monadMap : b.toMonad ⟶ a.toMonad where
  app := transform a b K i
  naturality X Y f := by
    change V.map (G.map f) ≫ transform a b K i Y = transform a b K i X ≫ U.map (F.map f)
    erw [transform,transform,← V.map_comp_assoc,mate_natural,V.map_comp,assoc,assoc]
    exact congrArg (_ ≫ ·) (i.inv.naturality (F.map f))
  app_η X := by
    change b.unit.app X ≫ transform a b K i X = a.unit.app X
    erw [transform,mate_unit_assoc,i.hom_inv_id_app,comp_id]
    rfl
  app_μ := transform_mul a b K i

instance [K.IsEquivalence] : IsIso (monadMap a b K i) := by
  let J := monadToFunctor C
  have (X : C) : IsIso ((J.map (monadMap a b K i)).app X) :=
    inferInstanceAs (IsIso (V.map (mate a b K i X) ≫ i.inv.app (F.obj X)))
  have := NatIso.isIso_of_isIso_app (J.map (monadMap a b K i))
  exact isIso_of_reflects_iso _ J

end CatLib.Bimonad.Cross
