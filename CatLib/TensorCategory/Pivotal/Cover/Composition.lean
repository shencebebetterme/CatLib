/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:22:27 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Cells

/-! # Functoriality of the pivotal cover in two dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E]
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal]

theorem image_id (X : PivotalPair C) : image (𝟭 C) X = X := by
  refine congrArg (fun i => (⟨X.obj,i⟩ : PivotalPair C)) (Iso.ext ?_)
  change X.lift.hom ≫ (doubleComparison (𝟭 C) X.obj).hom = X.lift.hom
  rw [double_id,comp_id]

theorem image_comp (X : PivotalPair C) :
    image (F ⋙ G) X = image G (image F X) := by
  refine congrArg (fun i => (⟨G.obj (F.obj X.obj),i⟩ : PivotalPair E)) (Iso.ext ?_)
  change G.map (F.map X.lift.hom) ≫ (doubleComparison (F ⋙ G) X.obj).hom =
    G.map (F.map X.lift.hom ≫ (doubleComparison F X.obj).hom) ≫
      (doubleComparison G (F.obj X.obj)).hom
  rw [double_comp,G.map_comp,assoc]

theorem underlying_eqToHom {X Y : PivotalPair C} (e : X = Y) :
    (eqToHom e).1 = eqToHom (congrArg PivotalPair.obj e) := by
  subst Y
  rfl

def mapId (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    map (𝟭 C) ≅ 𝟭 (PivotalPair C) :=
  NatIso.ofComponents (fun X => eqToIso (image_id X)) fun {X Y} f => by
    apply Subtype.ext
    change f.1 ≫ (eqToHom (image_id Y)).1 = (eqToHom (image_id X)).1 ≫ f.1
    rw [underlying_eqToHom,underlying_eqToHom]
    exact (comp_id _).trans (id_comp _).symm

def mapComp : map (F ⋙ G) ≅ map F ⋙ map G :=
  NatIso.ofComponents (fun X => eqToIso (image_comp F G X)) fun {X Y} f => by
    apply Subtype.ext
    change G.map (F.map f.1) ≫ (eqToHom (image_comp F G Y)).1 =
      (eqToHom (image_comp F G X)).1 ≫ G.map (F.map f.1)
    rw [underlying_eqToHom,underlying_eqToHom]
    exact (comp_id _).trans (id_comp _).symm

theorem map_id : map (𝟭 C) = 𝟭 (PivotalPair C) :=
  CategoryTheory.Functor.ext_of_iso (mapId C) image_id (fun _ => rfl)

theorem map_comp : map (F ⋙ G) = map F ⋙ map G :=
  CategoryTheory.Functor.ext_of_iso (mapComp F G) (image_comp F G) (fun _ => rfl)

theorem mapId_app (X : PivotalPair C) : ((mapId C).hom.app X).1 = 𝟙 X.obj :=
  underlying_eqToHom (image_id X)

theorem mapComp_app (X : PivotalPair C) :
    ((mapComp F G).hom.app X).1 = 𝟙 (G.obj (F.obj X.obj)) :=
  underlying_eqToHom (image_comp F G X)

instance mapId_monoidal : (mapId C).hom.IsMonoidal where
  unit := by
    apply Subtype.ext
    change 𝟙 (𝟙_ C) ≫ ((mapId C).hom.app (𝟙_ (PivotalPair C))).1 = 𝟙 _
    erw [mapId_app,id_comp]
    rfl
  tensor X Y := by
    apply Subtype.ext
    change 𝟙 (X.obj ⊗ Y.obj) ≫ ((mapId C).hom.app (X ⊗ Y)).1 =
      (((mapId C).hom.app X).1 ⊗ₘ ((mapId C).hom.app Y).1) ≫ 𝟙 _
    erw [mapId_app,mapId_app,mapId_app,id_tensorHom_id,id_comp]

instance mapComp_monoidal : (mapComp F G).hom.IsMonoidal where
  unit := by
    apply Subtype.ext
    change ε (F ⋙ G) ≫ ((mapComp F G).hom.app (𝟙_ (PivotalPair C))).1 = ε (F ⋙ G)
    erw [mapComp_app,comp_id]
  tensor X Y := by
    apply Subtype.ext
    change μ (F ⋙ G) X.obj Y.obj ≫ ((mapComp F G).hom.app (X ⊗ Y)).1 =
      (((mapComp F G).hom.app X).1 ⊗ₘ ((mapComp F G).hom.app Y).1) ≫ μ (F ⋙ G) X.obj Y.obj
    erw [mapComp_app,mapComp_app,mapComp_app,id_tensorHom_id,id_comp,comp_id]

/-- Shimizu, Theorem 4.6, horizontal composition of 2-cells. -/
theorem cell_horizontal {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal]
    {G G' : D ⥤ E} [G.Monoidal] [G'.Monoidal] (a : F ⟶ F') (b : G ⟶ G')
    [a.IsMonoidal] [b.IsMonoidal] :
    cell (a ◫ b) ≫ (mapComp F' G').hom = (mapComp F G).hom ≫ (cell a ◫ cell b) := by
  ext X
  rw [NatTrans.comp_app,NatTrans.comp_app,NatTrans.hcomp_app]
  apply Subtype.ext
  change (a ◫ b).app X.obj ≫ ((mapComp F' G').hom.app X).1 =
    ((mapComp F G).hom.app X).1 ≫ (b.app (F.obj X.obj) ≫ G'.map (a.app X.obj))
  erw [mapComp_app,mapComp_app,id_comp,comp_id,NatTrans.hcomp_app]

theorem cell_leftUnitor :
    cell F.leftUnitor.hom =
      (mapComp (𝟭 C) F).hom ≫ Functor.whiskerRight (mapId C).hom (map F) ≫
        (map F).leftUnitor.hom := by
  ext X
  rw [NatTrans.comp_app,NatTrans.comp_app,Functor.whiskerRight_app]
  apply Subtype.ext
  change 𝟙 (F.obj X.obj) = ((mapComp (𝟭 C) F).hom.app X).1 ≫
    F.map ((mapId C).hom.app X).1 ≫ 𝟙 _
  erw [mapComp_app,mapId_app,F.map_id,id_comp,id_comp]
  rfl

theorem cell_rightUnitor :
    cell F.rightUnitor.hom =
      (mapComp F (𝟭 D)).hom ≫ Functor.whiskerLeft (map F) (mapId D).hom ≫
        (map F).rightUnitor.hom := by
  ext X
  rw [NatTrans.comp_app,NatTrans.comp_app,Functor.whiskerLeft_app]
  apply Subtype.ext
  change 𝟙 (F.obj X.obj) = ((mapComp F (𝟭 D)).hom.app X).1 ≫
    ((mapId D).hom.app ((map F).obj X)).1 ≫ 𝟙 _
  erw [mapComp_app,mapId_app,id_comp,id_comp]
  rfl

theorem cell_associator {B : Type*} [Category* B] [MonoidalCategory B] [RightRigidCategory B]
    (H : E ⥤ B) [H.Monoidal] :
    cell (Functor.associator F G H).hom ≫ (mapComp F (G ⋙ H)).hom ≫
      Functor.whiskerLeft (map F) (mapComp G H).hom =
    (mapComp (F ⋙ G) H).hom ≫ Functor.whiskerRight (mapComp F G).hom (map H) ≫
      (Functor.associator (map F) (map G) (map H)).hom := by
  ext X
  simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app]
  apply Subtype.ext
  change 𝟙 (H.obj (G.obj (F.obj X.obj))) ≫ ((mapComp F (G ⋙ H)).hom.app X).1 ≫
    ((mapComp G H).hom.app ((map F).obj X)).1 = ((mapComp (F ⋙ G) H).hom.app X).1 ≫
    H.map ((mapComp F G).hom.app X).1 ≫ 𝟙 _
  erw [mapComp_app,mapComp_app,mapComp_app,mapComp_app,H.map_id,id_comp,id_comp]

end CatLib.FusionCenter.PivotalPair
