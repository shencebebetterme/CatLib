/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:13:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Filtered
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono


/-! # Factoring elements through one representable

For Y in D take the filtered diagram of representables at F(X)
indexed by all maps from F(X) to Y. Its colimit maps canonically
to the representable at Y. After restriction along a full F this
map is already invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

variable {k} (F : Rex k C D) (Y : D)

abbrev Stage := CostructuredArrow F.obj Y

theorem stages_filtered [HasFiniteColimits C] : IsFiltered (Stage F Y) := by
  have : PreservesFiniteColimits F.obj := F.property.1
  have := coflat_of_preservesFiniteColimits F.obj
  infer_instance

abbrev diagram : Stage F Y ⥤ Dᵒᵖ ⥤ ModuleCat.{u} k :=
  CostructuredArrow.proj F.obj Y ⋙ F.obj ⋙ linearYoneda k D

def densityCocone : Cocone (diagram F Y) where
  pt := (linearYoneda k D).obj Y
  ι :=
    { app t := (linearYoneda k D).map t.hom
      naturality t s f := by
        change (linearYoneda k D).map (F.obj.map f.left) ≫ (linearYoneda k D).map s.hom =
          (linearYoneda k D).map t.hom ≫ 𝟙 _
        rw [← Functor.map_comp,CostructuredArrow.w,comp_id] }

variable [HasFiniteColimits C]
attribute [local instance] stages_filtered

/-- This colimit of representables is still left exact. -/
def approximation : Lex k D :=
  filtered (diagram F Y) (fun t => (rep k (F.obj.obj t.left)).property)

def density : approximation F Y ⟶ rep k Y :=
  ObjectProperty.homMk (colimit.desc (diagram F Y) (densityCocone F Y))

def leg (t : Stage F Y) (Z : D) : ModuleCat.of k (Z ⟶ F.obj.obj t.left) ⟶
    (approximation F Y).obj.obj (op Z) :=
  (colimit.ι (diagram F Y) t).app (op Z)

theorem element (Z : D) (x : (approximation F Y).obj.obj (op Z)) :
    ∃ t : Stage F Y, ∃ a : Z ⟶ F.obj.obj t.left, leg F Y t Z a = x :=
  exists_rep (diagram F Y) (op Z) x

theorem leg_density (t : Stage F Y) (Z : D) (a : Z ⟶ F.obj.obj t.left) :
    (density F Y).hom.app (op Z) (leg F Y t Z a) = a ≫ t.hom := by
  have h := NatTrans.congr_app (colimit.ι_desc (densityCocone F Y) t) (op Z)
  exact congrArg (fun f => ModuleCat.Hom.hom f a) h

/-- A representative over F(X) can be reindexed along any lift of its map. -/
theorem leg_map (t : Stage F Y) (X : C) (f : X ⟶ t.left) :
    leg F Y t (F.obj.obj X) (F.obj.map f) =
      leg F Y (CostructuredArrow.mk (F.obj.map f ≫ t.hom)) _ (𝟙 _) := by
  let u : CostructuredArrow.mk (S := F.obj) (F.obj.map f ≫ t.hom) ⟶ t :=
    CostructuredArrow.homMk f rfl
  have h := NatTrans.congr_app (colimit.w (diagram F Y) u) (op (F.obj.obj X))
  have e := congrArg (fun g => ModuleCat.Hom.hom g (𝟙 (F.obj.obj X))) h
  change leg F Y t _ (𝟙 (F.obj.obj X) ≫ F.obj.map f) = _ at e
  rwa [id_comp] at e

theorem leg_full [F.obj.Full] (t : Stage F Y) (X : C) (f : F.obj.obj X ⟶ F.obj.obj t.left) :
    leg F Y t _ f = leg F Y (CostructuredArrow.mk (f ≫ t.hom)) _ (𝟙 _) := by
  obtain ⟨f,rfl⟩ := F.obj.map_surjective f
  exact leg_map F Y t X f

theorem density_on_image [F.obj.Full] (X : C) :
    IsIso ((density F Y).hom.app (op (F.obj.obj X))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y e
    obtain ⟨s,a,rfl⟩ := element F Y _ x
    obtain ⟨t,b,rfl⟩ := element F Y _ y
    rw [leg_density,leg_density] at e
    rw [leg_full F Y s X a,leg_full F Y t X b,e]
  · intro f
    let t : Stage F Y := CostructuredArrow.mk (Y := X) f
    exact ⟨leg F Y t _ (𝟙 _),(leg_density F Y t _ _).trans (id_comp _)⟩

theorem density_isIso [HasFiniteColimits D] [(pullLex F).IsEquivalence] :
    IsIso (density F Y) := by
  have := (fullyFaithful F).full
  let e := (pullLex F).map (density F Y)
  let I := (leftExact k C (ModuleCat.{u} k)).ι
  have : ∀ X, IsIso ((I.map e).app X) := fun X => density_on_image F Y X.unop
  have : IsIso (I.map e) := NatIso.isIso_of_isIso_app _
  have : IsIso e := isIso_of_reflects_iso _ I
  exact isIso_of_reflects_iso _ (pullLex F)

/-- The identity of Y factors through one object in the image of F. -/
theorem retract [HasFiniteColimits D] [(pullLex F).IsEquivalence] :
    ∃ X : C, ∃ i : Y ⟶ F.obj.obj X, ∃ p : F.obj.obj X ⟶ Y, i ≫ p = 𝟙 Y := by
  have := density_isIso F Y
  let e := (leftExact k D (ModuleCat.{u} k)).ι.mapIso (asIso (density F Y))
  obtain ⟨t,a,ha⟩ := element F Y Y (e.inv.app (op Y) (𝟙 Y))
  refine ⟨t.left,a,t.hom,?_⟩
  rw [← leg_density F Y t Y a,ha]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((e.app (op Y)).inv_hom_id)) (𝟙 Y)

end CatLib.Kelly
