/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:30:18 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Equivalent

/-! # Transporting a bar complex along equivalences of both categories
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
variable {C M : Type*} [Category.{v} C] [Category.{v} M]
  {D N : Type*} [Category* D] [Category* N]
  {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
  (f : N ≌ D)
local notation "b" => Adjunction.comp (CategoryTheory.Equivalence.toAdjunction f) a

/-- Precomposing the left adjoint with an equivalence leaves the
comonad unchanged up to the counit of that equivalence. -/
def changeBase : Interchange a.counit (b).counit (𝟭 C) where
  iso := NatIso.ofComponents (fun X => L.mapIso (f.counitIso.app (U.obj X))) (by
    intro X Y g
    exact (L.map_comp _ _).symm.trans ((congrArg L.map
      (f.counitIso.hom.naturality (U.map g))).trans (L.map_comp _ _)))
  counit X := by
    change L.map (f.counitIso.hom.app (U.obj X)) ≫ a.counit.app X = _
    simp [Adjunction.comp]

def changeBaseIso [Preadditive C] (k : Type*) [CommRing k] [Linear k C] (X Y : C) :
    complex a.counit X k Y ≅ complex (b).counit X k Y :=
  (changeBase a f).adjointIso k Adjunction.id X Y

variable (e : M ≌ C) {V : M ⥤ N} (w : V ⋙ f.functor ≅ e.functor ⋙ U)

/-- The commuting square with the bottom equivalence moved to the right. -/
def changeSquare : V ≅ e.functor ⋙ U ⋙ f.inverse :=
  V.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft V f.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight w f.inverse ≪≫
      Functor.associator _ _ _

/-- An adjunction for the new restriction, transported from the original one. -/
def changeAdjunction : (f.functor ⋙ L) ⋙ e.inverse ⊣ V :=
  ((b).comp e.symm.toAdjunction).ofNatIsoRight (changeSquare f e w).symm

/-- Bar cochains across a square of equivalences, for *any* left adjoint
to the new restriction. -/
def changeBothIso {R : N ⥤ M} (c : R ⊣ V) [Preadditive C] [Preadditive M]
    (k : Type*) [CommRing k] [Linear k C] [Linear k M]
    [e.functor.Additive] [e.functor.Linear k] (X Y : M) {Z W : C}
    (i : e.functor.obj X ≅ Z) (j : e.functor.obj Y ≅ W) :
    complex c.counit X k Y ≅ complex a.counit Z k W :=
  equivalentIso c (b) e (changeSquare f e w) k X Y i j ≪≫
    (changeBaseIso a f k Z W).symm

end CatLib.Bar
