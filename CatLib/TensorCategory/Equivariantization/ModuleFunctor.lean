/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:32:52 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-!
# Equivariantization on functors and natural transformations

An equivariant functor is a module functor over `Discrete G`. Its
lineator `S_g F(X) ≅ F(T_g X)` sends `u_g : T_g X ≅ X` to an equivariant
structure on `F(X)`. This construction acts on module transformations,
is compatible with composition, and takes equivalences to equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction CategoricalGroupAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace CategoricalGroupAction

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]

/-- The lineator of a module functor over `Discrete G` as a natural isomorphism
`S_g ∘ F ≅ F ∘ T_g`. The action coherence is carried by `F.LeftLinear`. -/
def lineatorIso (F : C ⥤ D) [F.LeftLinear (Discrete G)] (g : G) :
    F ⋙ act D g ≅ act C g ⋙ F :=
  NatIso.ofComponents (fun X => μₗIso F (Discrete.mk g) X)
    (fun f => μₗ_naturality_right F (Discrete.mk g) f)

end CategoricalGroupAction

namespace EquivariantObject

variable {G C D P : Type*} [Group G] [Category* C] [Category* D] [Category* P]
  [CategoricalGroupAction G C] [CategoricalGroupAction G D] [CategoricalGroupAction G P]
  (F : ModuleFunctor (Discrete G) C D)

local notation "L" => F.toFunctor

/-- A lineator commutes with multiplication of the actions, using
`γ(g,h) : T_g T_h ≅ T_(g*h)` on source and target. -/
@[reassoc] theorem lineator_mul (g h : G) (X : C) :
    (act D g).map (μₗ (L) (Discrete.mk h) X) ≫ μₗ (L) (Discrete.mk g) ((act C h).obj X) ≫
      (L).map ((mulIso C g h).hom.app X) =
      (mulIso D g h).hom.app ((L).obj X) ≫ μₗ (L) (Discrete.mk (g*h)) X := by
  apply (cancel_epi ((mulIso D g h).inv.app ((L).obj X))).mp
  rw [Iso.inv_hom_id_app_assoc, ← Category.assoc _ _ ((L).map _), ← Category.assoc]
  have e := μₗ_associativity (L) (Discrete.mk g) (Discrete.mk h) X
  erw [← e, Category.assoc, ← Functor.map_comp]
  change _ ≫ (L).map ((mulIso C g h).inv.app X ≫ (mulIso C g h).hom.app X) = _
  rw [Iso.inv_hom_id_app, (L).map_id, Category.comp_id]
  rfl

/-- The object `F(X)` with structure maps `μₗ(g,X) ≫ F(u_g)`. -/
def mapObject (X : EquivariantObject G C) : EquivariantObject G D where
  obj := (L).obj X.obj
  u g := μₗIso (L) (Discrete.mk g) X.obj ≪≫ (L).mapIso (X.u g)
  mul g h := by
    simp only [Iso.trans_hom, μₗIso, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    erw [μₗ_naturality_right_assoc, ← Functor.map_comp, X.mul, Functor.map_comp,
      lineator_mul_assoc]

/-- The functor `Fᴳ : Cᴳ ⥤ Dᴳ` on objects with descent data. -/
def mapFunctor : EquivariantObject G C ⥤ EquivariantObject G D where
  obj := mapObject F
  map {X Y} f := {
    hom := (L).map f.hom
    comm g := by
      change (μₗ (L) (Discrete.mk g) X.obj ≫ (L).map (X.u g).hom) ≫ (L).map f.hom =
        (act D g).map ((L).map f.hom) ≫ μₗ (L) (Discrete.mk g) Y.obj ≫ (L).map (Y.u g).hom
      rw [Category.assoc, ← Functor.map_comp, f.comm, Functor.map_comp]
      exact (μₗ_naturality_right_assoc (L) (Discrete.mk g) f.hom _).symm }
  map_id X := Hom.ext ((L).map_id X.obj)
  map_comp f p := Hom.ext ((L).map_comp f.hom p.hom)

/-- Equivariantization leaves the action of `F` on underlying maps unchanged. -/
@[simp] theorem mapFunctor_map_hom {X Y : EquivariantObject G C} (p : X ⟶ Y) :
    ((mapFunctor F).map p).hom = (L).map p.hom := rfl

/-- A transformation intertwining lineators descends componentwise. -/
def mapTransformation {F H : ModuleFunctor (Discrete G) C D} (e : F ⟶ H) :
    mapFunctor F ⟶ mapFunctor H where
  app X := {
    hom := e.hom.app X.obj
    comm g := by
      change (μₗ F.toFunctor (Discrete.mk g) X.obj ≫ F.toFunctor.map (X.u g).hom) ≫ _ =
        _ ≫ μₗ H.toFunctor (Discrete.mk g) X.obj ≫ H.toFunctor.map (X.u g).hom
      rw [Category.assoc, e.hom.naturality, ← Category.assoc, e.comm, Category.assoc]
      rfl }
  naturality X Y p := Hom.ext (e.hom.naturality p.hom)

/-- Functoriality on the category of equivariant functors and their transformations. -/
def onFunctors (G C D : Type*) [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D] :
    ModuleFunctor (Discrete G) C D ⥤ (EquivariantObject G C ⥤ EquivariantObject G D) where
  obj := mapFunctor
  map := mapTransformation
  map_id _ := NatTrans.ext (funext fun _ => Hom.ext rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => Hom.ext rfl)

/-- The comparison `(Id_C)ᴳ ≅ Id_(Cᴳ)` has identity components. -/
def mapIdIso (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C] :
    mapFunctor (ModuleFunctor.id (Discrete G) C) ≅ 𝟭 (EquivariantObject G C) :=
  NatIso.ofComponents (fun X => isoMk (Iso.refl X.obj) fun g => by
    change (𝟙 _ ≫ (X.u g).hom) ≫ 𝟙 _ = (act C g).map (𝟙 X.obj) ≫ (X.u g).hom
    rw [Category.comp_id, (act C g).map_id]) (fun f => Hom.ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

/-- The comparison `(H ∘ F)ᴳ ≅ Hᴳ ∘ Fᴳ` also has identity components. -/
def mapCompIso (H : ModuleFunctor (Discrete G) D P) :
    mapFunctor (F.comp H) ≅ mapFunctor F ⋙ mapFunctor H :=
  NatIso.ofComponents (fun X => isoMk (Iso.refl (H.toFunctor.obj ((L).obj X.obj))) fun g => by
    change ((μₗ H.toFunctor (Discrete.mk g) ((L).obj X.obj) ≫
      H.toFunctor.map (μₗ (L) (Discrete.mk g) X.obj)) ≫ H.toFunctor.map ((L).map (X.u g).hom)) ≫
      𝟙 _ = (act P g).map (𝟙 _) ≫ μₗ H.toFunctor (Discrete.mk g) ((L).obj X.obj) ≫
      H.toFunctor.map (μₗ (L) (Discrete.mk g) X.obj ≫ (L).map (X.u g).hom)
    rw [Category.comp_id, (act P g).map_id, Category.id_comp, Category.assoc, Functor.map_comp])
    (fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- A module equivalence over `Discrete G` induces an equivalence on equivariantizations.
The inverse uses the mate lineator on the original quasi-inverse. -/
def mapEquivalence (e : ModuleEquivalence (Discrete G) C D) :
    EquivariantObject G C ≌ EquivariantObject G D :=
  CategoryTheory.Equivalence.mk (mapFunctor e.toModuleFunctor) (mapFunctor e.inverse.toModuleFunctor)
    ((mapIdIso G C).symm ≪≫ (onFunctors G C C).mapIso e.unitIso ≪≫
      mapCompIso e.toModuleFunctor e.inverse.toModuleFunctor)
    ((mapCompIso e.inverse.toModuleFunctor e.toModuleFunctor).symm ≪≫
      (onFunctors G D D).mapIso e.counitIso ≪≫ mapIdIso G D)

end EquivariantObject
end CatLib
