/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:32:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Transporting a monoid augmentation through a tensor square -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    {F : A ⥤ B} {U : B ⥤ D} {V : A ⥤ C} {G : C ⥤ D}
    [F.LaxMonoidal] [U.LaxMonoidal] [V.LaxMonoidal] [G.LaxMonoidal]

set_option backward.isDefEq.respectTransparency false
open scoped CategoryTheory.Obj

/-- A monoidal square transports maps out of an algebra via its comparison. -/
def mapAlgebraAcross (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal] (M : Mon A) {P : Mon C}
    (v : V.mapMon.obj M ⟶ P) : U.mapMon.obj (F.mapMon.obj M) ⟶ G.mapMon.obj P :=
  (Functor.mapMonCompIso (F := F) (G := U)).inv.app M ≫
    (Functor.mapMonNatTrans α).app M ≫
      (Functor.mapMonCompIso (F := V) (G := G)).hom.app M ≫ G.mapMon.map v

@[simp] theorem mapAlgebraAcross_hom (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal]
    (M : Mon A) {P : Mon C} (v : V.mapMon.obj M ⟶ P) :
    (mapAlgebraAcross α M v).hom = α.app M.X ≫ G.map v.hom := by
  change 𝟙 _ ≫ α.app M.X ≫ 𝟙 _ ≫ G.map v.hom = _
  rw [Category.id_comp, Category.id_comp]

variable [IsIso (ε G)]

/-- A monoidal comparison between two composites carries an augmentation of
`V(M)` to one of `U(F(M))`. Only the functor carrying the augmentation needs
an invertible unit comparison. -/
def mapAugmentation (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal] (M : Mon A)
    (χ : V.mapMon.obj M ⟶ Mon.trivial C) :
    U.mapMon.obj (F.mapMon.obj M) ⟶ Mon.trivial D :=
  let := G.monObjObj (𝟙_ C)
  mapAlgebraAcross α M χ ≫ (Mon.mkIso' (asIso (ε G))).inv

@[simp] theorem mapAugmentation_hom (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal] (M : Mon A)
    (χ : V.mapMon.obj M ⟶ Mon.trivial C) :
    (mapAugmentation α M χ).hom = α.app M.X ≫ G.map χ.hom ≫ inv (ε G) := by
  change (mapAlgebraAcross α M χ).hom ≫ inv (ε G) = _
  rw [mapAlgebraAcross_hom, Category.assoc]

/-- A comparison that evaluates the smaller algebra by a given character
retains this property after transportation through a monoidal square. -/
theorem mapAugmentation_fiber (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal] {M N : Mon A}
    {P : Mon C} (χ : V.mapMon.obj M ⟶ Mon.trivial C) (u : M ⟶ N) (v : V.mapMon.obj N ⟶ P)
    (h : V.map u.hom ≫ v.hom = χ.hom ≫ MonObj.one (X := P.X)) :
    U.map (F.map u.hom) ≫ (mapAlgebraAcross α N v).hom =
      (mapAugmentation α M χ).hom ≫ MonObj.one (X := (G.mapMon.obj P).X) := by
  have a : U.map (F.map u.hom) ≫ α.app N.X = α.app M.X ≫ G.map (V.map u.hom) :=
    α.naturality u.hom
  rw [mapAlgebraAcross_hom, mapAugmentation_hom, ← Category.assoc, a, Category.assoc,
    ← G.map_comp, h, G.map_comp]
  change _ = _ ≫ ε G ≫ G.map (MonObj.one (X := P.X))
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]

end CatLib
