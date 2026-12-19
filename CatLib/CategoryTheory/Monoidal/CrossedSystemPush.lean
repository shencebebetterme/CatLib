/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:56:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorFunctorTransport
public import CatLib.CategoryTheory.Monoidal.CrossedSystemImage
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # Postcomposition of crossed-system images by a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.Image
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Functor.Monoidal
open TensorTransport TensorTransport.Tracks
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {G C D E : Type*} [Group G] [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {P : CrossedSystem G C} {J : C ⥤ D} [J.Monoidal]
  (A : P.Image J) (F : D ⥤ E) [F.Monoidal] {g h m : G}
set_option backward.isDefEq.respectTransparency false

def sendCross (g : G) (V : C) :=
  send (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _) (A.cross g V)

def sendProduct (g h : G) :=
  send (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _) (A.product g h)

theorem tracksCross (g : G) (V : C) :
    Tracks (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _)
      (A.cross g V).hom (A.sendCross F g V).hom := sent _ _ _

theorem tracksProduct (g h : G) :
    Tracks (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _)
      (A.product g h).hom (A.sendProduct F g h).hom := sent _ _ _

theorem tracksAt (p : g*h = m) :
    Tracks (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _)
      (A.prodAt p).hom
      (whiskerLeftIso _ (eqToIso (congrArg (fun x => F.obj (A.line x)) p.symm)) ≪≫
        A.sendProduct F g h).hom := by
  subst m
  simp only [prod_self,eqToIso_refl,Iso.trans_hom,whiskerLeftIso_hom,Iso.refl_hom,
    whiskerLeft_id,id_comp]
  exact A.tracksProduct F g h

def push : P.Image (J ⋙ F) where
  line g := F.obj (A.line g)
  inv g := (A.inv g).map F
  cross := A.sendCross F
  product := A.sendProduct F
  natural g {V W} f :=
    (((point_map F _).right (point F _)).comp (A.tracksCross F g W)).eq
      ((A.tracksCross F g V).comp ((point_map F _).left (point F _))) (A.natural g f)
  tensor g V W :=
    ((A.tracksCross F g (V ⊗ W)).comp ((delta J F V W).left (point F _))).eq
      ((((point_map F _).comp (delta J F _ _)).right (point F _)).comp
        ((A.tracksCross F g V).stacked (A.tracksCross F g W))) (A.tensor g V W)
  double g h V :=
    (paired J ((A.tracksCross F g _).through (A.tracksCross F h V))
      (A.tracksProduct F g h)).eq
      (((point_map F _).right (point F _)).comp
        (paired J ((A.tracksProduct F g h).add_last (point F _)) (A.tracksCross F (g*h) V)))
      (A.double g h V)
  triple g h l :=
    ((lifted J (A.tracksProduct F h l) (A.tracksProduct F g (h*l)) (A.tracksCross F g _)).comp
      (Tracks.associator _ _ _).inv).eq
      (((point_map F _).right (point F _)).comp
        (paired J ((A.tracksProduct F g h).add_last (point F _)) (A.tracksAt F (mul_assoc g h l))))
      (A.triple g h l)

theorem tracksProdAt (p : g*h = m) :
    Tracks (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _)
      (A.prodAt p).hom ((A.push F).prodAt p).hom := A.tracksAt F p

theorem tracksLineEval (p : g*h = m) (Y : C) :
    Tracks (point F _ ⊠ᵗ point F _) (point F _ ⊠ᵗ point F _ ⊠ᵗ point F _)
      (A.lineEval p Y).hom ((A.push F).lineEval p Y).hom :=
  lifted J (d := Iso.refl _) (d' := Iso.refl _) (ident _)
    (A.tracksProdAt F p) (A.tracksCross F g Y)

theorem tracksEval (p : g*h = m) (X Y : C) :
    Tracks (point F _ ⊠ᵗ point F _) ((point F _ ⊠ᵗ point F _) ⊠ᵗ point F _ ⊠ᵗ point F _)
      (A.evalIso p X Y).hom ((A.push F).evalIso p X Y).hom :=
  paired J (add_last (d := Iso.refl _) (d' := Iso.refl _) (ident _) _)
    (A.tracksLineEval F p Y)

theorem push_eval (p : g*h = m) (X Y : C) :
    F.map (A.evalIso p X Y).hom ≫ δ F _ _ ≫ (δ F _ _ ⊗ₘ δ F _ _) =
      δ F _ _ ≫ ((A.push F).evalIso p X Y).hom := by
  have u := A.tracksEval F p X Y
  simp only [Tracks,TensorTransport.tensor,point,Iso.trans_hom,Iso.refl_hom,tensorIso_hom,
    id_tensorHom,whiskerLeft_id,comp_id] at u
  exact u

end CatLib.CrossedSystem.Image
