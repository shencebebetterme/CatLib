/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:40:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorFunctorEdges
public import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation

/-! # Images of the generators of a crossed product under a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees FactorImage
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {G C D : Type*} [Group G] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {P : CrossedSystem G C} {J : C ⥤ D} [J.Monoidal]
  {g h l m n i : G}
set_option backward.isDefEq.respectTransparency false

/-- Images of lines, with the crossing and product isomorphisms. The three
compatibilities are the images of the defining equations for ψ, χ and ω. -/
structure Image (P : CrossedSystem G C) (J : C ⥤ D) [J.Monoidal] where
  line : G → D
  inv (g : G) : IsTensorInvertible (line g)
  cross (g : G) (V : C) : J.obj ((P.twist g).obj V) ⊗ line g ≅ line g ⊗ J.obj V
  product (g h : G) : J.obj (P.factor g h) ⊗ line (g*h) ≅ line g ⊗ line h
  natural (g : G) {V W : C} (f : V ⟶ W) :
    J.map ((P.twist g).map f) ▷ line g ≫ (cross g W).hom = (cross g V).hom ≫ line g ◁ J.map f
  tensor (g : G) (V W : C) :
    (cross g (V ⊗ W)).hom ≫ line g ◁ δ J V W =
      (J.map (P.psi g V W).hom ≫ δ J _ _) ▷ line g ≫ (stack (cross g V) (cross g W)).hom
  double (g h : G) (V : C) :
    (pair J (across (cross g ((P.twist h).obj V)) (cross h V)) (product g h)).hom =
      J.map (P.chi g h V).hom ▷ line (g*h) ≫
        (pair J (FactorTrees.append (product g h) _) (cross (g*h) V)).hom
  triple (g h l : G) :
    (liftPair J (product h l) (product g (h*l)) (cross g (P.factor h l))).hom ≫
        (α_ (line g) (line h) (line l)).inv =
      J.map (P.omega g h l).hom ▷ line (g*(h*l)) ≫
        (pair J (FactorTrees.append (product g h) _)
          (whiskerLeftIso _ (eqToIso (congrArg line (mul_assoc g h l).symm)) ≪≫ product (g*h) l)).hom

namespace Image
variable (A : P.Image J)

def prodAt (p : g*h = m) : J.obj (P.factor g h) ⊗ A.line m ≅ A.line g ⊗ A.line h :=
  whiskerLeftIso _ (eqToIso (congrArg A.line p.symm)) ≪≫ A.product g h

theorem prod_self (g h : G) : A.prodAt (rfl : g*h = g*h) = A.product g h := by
  apply Iso.ext
  simp [prodAt]

theorem doubleAt (p : g*h = m) (V : C) :
    (pair J (across (A.cross g ((P.twist h).obj V)) (A.cross h V)) (A.prodAt p)).hom =
      J.map (P.chiAt p V).hom ▷ A.line m ≫
        (pair J (FactorTrees.append (A.prodAt p) _) (A.cross m V)).hom := by
  subst m
  rw [prod_self]
  exact A.double g h V

theorem tripleAt (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i) :
    (liftPair J (A.prodAt q) (A.prodAt e) (A.cross g (P.factor h l))).hom ≫
        (α_ (A.line g) (A.line h) (A.line l)).inv =
      J.map (P.omegaAt l p q).hom ▷ A.line i ≫
        (pair J (FactorTrees.append (A.prodAt p) _) (A.prodAt d)).hom := by
  subst m n e
  simp only [prod_self]
  exact A.triple g h l

def lineEval (p : g*h = m) (Y : C) :
    J.obj ((P.R g h).obj Y) ⊗ A.line m ≅ A.line g ⊗ (J.obj Y ⊗ A.line h) :=
  liftPair J (Iso.refl _) (A.prodAt p) (A.cross g Y)

def evalIso (p : g*h = m) (X Y : C) :
    J.obj (P.mul g h X Y) ⊗ A.line m ≅ (J.obj X ⊗ A.line g) ⊗ (J.obj Y ⊗ A.line h) :=
  pair J (FactorTrees.append (Iso.refl _) _) (A.lineEval p Y)

theorem compose_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (Z : C) :
    (liftPair J (A.lineEval q Z) (A.prodAt e) (A.cross g ((P.R h l).obj Z))).hom ≫
        (α_ (A.line g) (A.line h) (J.obj Z ⊗ A.line l)).inv =
      J.map (P.compose l p q Z).hom ▷ A.line i ≫
        (pair J (FactorTrees.append (A.prodAt p) _) (A.lineEval d Z)).hom := by
  simp only [CrossedSystem.compose,FactorTranslation.right, FactorSquare.pass, FactorTrees.insert,
    Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, comp_id, assoc]
  exact FactorImage.lift_insert J (Iso.refl _) (A.prodAt q) (A.prodAt e) (A.prodAt p) (A.prodAt d)
    _ _ _ _ _ _ _ _ (A.tensor g ((P.twist h).obj Z) (P.factor h l))
    (A.tripleAt l p q d e) (A.doubleAt p Z)

theorem move_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (Y Z : C) :
    (liftPair J (A.evalIso q Y Z) (A.prodAt e) (A.cross g (P.mul h l Y Z))).hom ≫
        (α_ (A.line g) (J.obj Y ⊗ A.line h) (J.obj Z ⊗ A.line l)).inv =
      J.map (P.move l p q Y Z).hom ▷ A.line i ≫
        (pair J (FactorTrees.append (A.lineEval p Y) _) (A.lineEval d Z)).hom := by
  simp only [CrossedSystem.move,FactorSquare.split,FactorTranslation.right,Iso.trans_hom,assoc]
  exact FactorImage.lift_append J (Iso.refl _) (A.lineEval q Z) (A.prodAt e) (A.prodAt p) (A.lineEval d Z)
    _ _ _ _ _ (A.tensor g Y ((P.R h l).obj Z)) (A.compose_eval l p q d e Z)

theorem reassociate_eval (l : G) (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i)
    (X Y Z : C) :
    (pair J (FactorTrees.append (Iso.refl (J.obj X ⊗ A.line g)) _)
      (liftPair J (A.evalIso q Y Z) (A.prodAt e) (A.cross g (P.mul h l Y Z)))).hom ≫
        (α_ _ _ _).inv =
      J.map (P.reassociate l p q X Y Z).hom ▷ A.line i ≫
        (pair J (FactorTrees.append (A.evalIso p X Y) _) (A.lineEval d Z)).hom :=
  FactorImage.append_inner J (Iso.refl _) _ (A.lineEval p Y) (A.lineEval d Z) _ (A.move_eval l p q d e Y Z)

end Image

end CatLib.CrossedSystem
