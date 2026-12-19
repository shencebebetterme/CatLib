/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:55:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorTransport
public import CatLib.CategoryTheory.Monoidal.FactorFunctorEdges

/-! # Transport of factor trees through monoidal functors -/

@[expose] public section
noncomputable section
namespace CatLib.TensorTransport.Tracks
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Functor.Monoidal
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
  {F : D ⥤ E} [F.Monoidal]
  {X Y Z T L M N U V A B : D} {X' Y' Z' T' L' M' N' U' V' A' B' : E}
open FactorTrees FactorImage
variable {x : F.obj X ≅ X'} {y : F.obj Y ≅ Y'} {z : F.obj Z ≅ Z'} {t : F.obj T ≅ T'}
  {l : F.obj L ≅ L'} {m : F.obj M ≅ M'} {n : F.obj N ≅ N'}
  {u : F.obj U ≅ U'} {v : F.obj V ≅ V'} {a : F.obj A ≅ A'} {b : F.obj B ≅ B'}
set_option backward.isDefEq.respectTransparency false

theorem add_last {d : U ⊗ M ≅ X} {d' : U' ⊗ M' ≅ X'} (h : Tracks (u ⊠ᵗ m) x d.hom d'.hom)
    (z : F.obj Z ≅ Z') :
    Tracks (u ⊠ᵗ m ⊠ᵗ z) (x ⊠ᵗ z) (FactorTrees.append d Z).hom (FactorTrees.append d' Z').hom :=
  (associator u m z).inv.comp (h.right z)

theorem pass_into {s : A ⊗ X ≅ X ⊗ U} {s' : A' ⊗ X' ≅ X' ⊗ U'}
    {d : U ⊗ M ≅ Y} {d' : U' ⊗ M' ≅ Y'}
    (h : Tracks (a ⊠ᵗ x) (x ⊠ᵗ u) s.hom s'.hom) (r : Tracks (u ⊠ᵗ m) y d.hom d'.hom) :
    Tracks (a ⊠ᵗ x ⊠ᵗ m) (x ⊠ᵗ y)
      (FactorTrees.insert s d).hom (FactorTrees.insert s' d').hom :=
  (associator a x m).inv.comp ((h.right m).comp ((associator x u m).comp (r.left x)))

theorem stacked {s : A ⊗ X ≅ X ⊗ U} {s' : A' ⊗ X' ≅ X' ⊗ U'}
    {d : B ⊗ X ≅ X ⊗ V} {d' : B' ⊗ X' ≅ X' ⊗ V'}
    (h : Tracks (a ⊠ᵗ x) (x ⊠ᵗ u) s.hom s'.hom)
    (r : Tracks (b ⊠ᵗ x) (x ⊠ᵗ v) d.hom d'.hom) :
    Tracks ((a ⊠ᵗ b) ⊠ᵗ x) (x ⊠ᵗ u ⊠ᵗ v) (stack s d).hom (stack s' d').hom :=
  (associator a b x).comp ((r.left a).comp (h.pass_into
    (d := Iso.refl _) (d' := Iso.refl _) (ident (u ⊠ᵗ v))))

theorem through {s : A ⊗ X ≅ X ⊗ B} {s' : A' ⊗ X' ≅ X' ⊗ B'}
    {d : B ⊗ Y ≅ Y ⊗ U} {d' : B' ⊗ Y' ≅ Y' ⊗ U'}
    (h : Tracks (a ⊠ᵗ x) (x ⊠ᵗ b) s.hom s'.hom)
    (r : Tracks (b ⊠ᵗ y) (y ⊠ᵗ u) d.hom d'.hom) :
    Tracks (a ⊠ᵗ x ⊠ᵗ y) ((x ⊠ᵗ y) ⊠ᵗ u) (across s d).hom (across s' d').hom :=
  (h.pass_into r).comp (associator x y u).inv

variable {C : Type*} [Category* C] [MonoidalCategory C] (J : C ⥤ D) [J.Monoidal]
  {R S W : C}

theorem paired {d : J.obj R ⊗ M ≅ X} {d' : F.obj (J.obj R) ⊗ M' ≅ X'}
    {e : J.obj S ⊗ L ≅ M} {e' : F.obj (J.obj S) ⊗ L' ≅ M'}
    (h : Tracks (point F (J.obj R) ⊠ᵗ m) x d.hom d'.hom)
    (r : Tracks (point F (J.obj S) ⊠ᵗ l) m e.hom e'.hom) :
    Tracks (point F (J.obj (R ⊗ S)) ⊠ᵗ l) x
      (pair J d e).hom (pair (J ⋙ F) d' e').hom :=
  ((delta J F R S).right l).comp ((associator _ _ l).comp ((r.left _).comp h))

theorem lifted {d : J.obj R ⊗ M ≅ Y} {d' : F.obj (J.obj R) ⊗ M' ≅ Y'}
    {e : J.obj S ⊗ L ≅ X ⊗ M} {e' : F.obj (J.obj S) ⊗ L' ≅ X' ⊗ M'}
    {s : J.obj W ⊗ X ≅ X ⊗ J.obj R} {s' : F.obj (J.obj W) ⊗ X' ≅ X' ⊗ F.obj (J.obj R)}
    (h : Tracks (point F (J.obj R) ⊠ᵗ m) y d.hom d'.hom)
    (r : Tracks (point F (J.obj S) ⊠ᵗ l) (x ⊠ᵗ m) e.hom e'.hom)
    (q : Tracks (point F (J.obj W) ⊠ᵗ x) (x ⊠ᵗ point F (J.obj R)) s.hom s'.hom) :
    Tracks (point F (J.obj (W ⊗ S)) ⊠ᵗ l) (x ⊠ᵗ y)
      (liftPair J d e s).hom (liftPair (J ⋙ F) d' e' s').hom :=
  paired J (q.pass_into h) r

end CatLib.TensorTransport.Tracks
