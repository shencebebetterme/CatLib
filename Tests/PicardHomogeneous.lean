/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:40:07 +08:00
-/
import CatLib.FusionCategory.Grading.PicardHomogeneous

/-! # Building homogeneous multiplication before the pentagon -/

noncomputable section
open CategoryTheory CatLib
open scoped Prod
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B) (a : P.Reassociation)

example : P.Presentation (P.homogeneousGrading a) := P.presentation a

example (g : G) (x : (P.piece g).carrier) :
    ((P.presentation a).ι g).obj x = (P.tag g).obj x := P.presentation_obj a g x

example {g h : G} (hg : g ≠ h) (x : (P.piece g).carrier) (y : (P.piece h).carrier)
    (f : (P.tag g).obj x ⟶ (P.tag h).obj y) : f = 0 :=
  OrthogonalSum.orthogonal f hg

example {g h : G} {x x' : (P.piece g).carrier} {y y' : (P.piece h).carrier}
    (f : x ⟶ x') (r : y ⟶ y') :
    (P.comparisons a).reassociation.map ((P.tag g).map f) ((P.tag h).map r) =
      (P.tag (g*h)).map ((P.product g h).tensor.obj.toFunctor.map (f ×ₘ r)) :=
  P.presentation_map a f r

#print axioms OrthogonalSum.fullyFaithful
#print axioms OrthogonalSum.hom_induction
#print axioms OrthogonalSum.Products.total
#print axioms OrthogonalSum.Products.restriction
#print axioms OrthogonalSum.Products.Comparisons.grading
#print axioms PicardMultiplication.homogeneousGrading
#print axioms PicardMultiplication.presentation
#print axioms PicardMultiplication.presentation_map
