/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:36:02 +08:00
-/
module

public import CatLib.TensorCategory.Extension.OrthogonalGrading
public import CatLib.FusionCategory.Grading.PicardPresentation
public import CatLib.FusionCategory.Grading.PicardTriple
public import CatLib.FusionCategory.Grading.PicardNonzero

/-!
# The homogeneous category of a Brauer–Picard multiplication

Form the orthogonal sum of the given categories `M_g`. A natural comparison
between the two threefold products in each degree gives a graded
reassociation on this category and a presentation by the original pieces.
This precedes the pentagon and introduces no unit or scalar data.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory Limits OrthogonalSum
open scoped Prod
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- The category of homogeneous objects. Distinct tags have zero Hom spaces. -/
abbrev Homogeneous := OrthogonalSum (fun g => (P.piece g).carrier)

/-- Put an object in its own degree. -/
abbrev tag (g : G) : (P.piece g).carrier ⥤ P.Homogeneous :=
  inclusion (fun h => (P.piece h).carrier) g

private theorem slice_additive {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) (h : PreservesFiniteColimits F) : F.Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact F.additive_of_preservesBinaryBiproducts

/-- The separately linear family of all specified universal multiplication functors. -/
def products : Products k (fun g => (P.piece g).carrier) P.Homogeneous where
  functor i j := (P.product i j).tensor.obj.toFunctor ⋙ P.tag (i*j)
  addLeft i j y := by
    let F := (P.product i j).tensor.obj.first y
    have : F.Additive := slice_additive F ((P.product i j).tensor.property.1 y).1
    exact inferInstanceAs (F ⋙ P.tag (i*j)).Additive
  addRight i j x := by
    let F := (P.product i j).tensor.obj.second x
    have : F.Additive := slice_additive F ((P.product i j).tensor.property.2 x).1
    exact inferInstanceAs (F ⋙ P.tag (i*j)).Additive
  linLeft i j y := by
    let F := (P.product i j).tensor.obj.first y
    have : F.Linear k := ((P.product i j).tensor.property.1 y).2
    exact inferInstanceAs ((F ⋙ P.tag (i*j)).Linear k)
  linRight i j x := by
    let F := (P.product i j).tensor.obj.second x
    have : F.Linear k := ((P.product i j).tensor.property.2 x).2
    exact inferInstanceAs ((F ⋙ P.tag (i*j)).Linear k)

/-- Relabel the target of a product by an equality of degrees. -/
def tagProductIso {g h t : G} (e : g*h = t) :
    P.products.functor g h ≅ P.multiplyTo e ⋙ P.tag t := by
  subst t
  exact Iso.refl _

variable (a : P.Reassociation)

/-- The associativity constraint as an isomorphism on tagged objects. -/
def reassociate (X Y Z : P.Homogeneous) :
    P.products.obj (P.products.obj X Y) Z ≅ P.products.obj X (P.products.obj Y Z) :=
  (P.tagProductIso (mul_assoc X.degree Y.degree Z.degree)).app
    (((P.product X.degree Y.degree).tensor.obj.toFunctor.obj (X.obj,Y.obj)),Z.obj) ≪≫
      (P.tag _).mapIso ((a X.degree Y.degree Z.degree).app (X.obj,Y.obj,Z.obj))

/-- The naturality squares of the triple-product comparisons survive the inclusion
of each product into the orthogonal sum. -/
def comparisons : P.products.Comparisons where
  app := P.reassociate a
  natural {i j l x x' y y' z z'} f g h := by
    let u := (P.product i j).tensor.obj.toFunctor.map (f ×ₘ g)
    let v := (P.product j l).tensor.obj.toFunctor.map (g ×ₘ h)
    let e := P.tagProductIso (mul_assoc i j l)
    let t := P.tag (i*(j*l))
    let r := a i j l
    have m := P.products.map_single (i := i*j) (j := l) u h
    have n := P.products.map_single (i := i) (j := j*l) f v
    refine (congrArg (· ≫ _) m).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) n.symm)
    have path := e.hom.naturality_assoc (u ×ₘ h) (t.map (r.hom.app (x',y',z')))
    refine path.trans ?_
    have q := congrArg t.map (r.hom.naturality (f ×ₘ g ×ₘ h))
    rw [Functor.map_comp, Functor.map_comp] at q
    exact (congrArg (e.hom.app _ ≫ ·) q).trans (Category.assoc _ _ _).symm

/-- The grading on the category assembled from the given pieces, with its
specified reassociations. Faithfulness follows from invertibility of the pieces. -/
def homogeneousGrading : (P.comparisons a).reassociation.GradedStructure k G :=
  (P.comparisons a).grading (fun _ _ _ _ => rfl)
    (fun i => by
      obtain ⟨x,hx⟩ := P.exists_nonzero i
      exact ⟨x, fun e => hx ((IsZero.iff_id_eq_zero _).mpr e)⟩)
    (fun i j x y hx hy e => by
      apply P.not_isZero (m := x) (n := y) (fun z => hx ((IsZero.iff_id_eq_zero _).mp z))
        (fun z => hy ((IsZero.iff_id_eq_zero _).mp z))
      apply (IsZero.iff_id_eq_zero _).mpr
      exact congrFun e ⟨rfl⟩)

/-- The canonical presentation uses the original categories `M_g`, the
identity on objects in each tag and the original multiplication functors. -/
def presentation : P.Presentation (P.homogeneousGrading a) where
  equiv g := (intoFiber (fun h => (P.piece h).carrier) g).asEquivalence
  additive g := inferInstanceAs (intoFiber (fun h => (P.piece h).carrier) g).Additive
  linear g := inferInstanceAs ((intoFiber (fun h => (P.piece h).carrier) g).Linear k)
  multiplication g h := P.products.restriction g h

/-- The comparison onto a component leaves its underlying object unchanged. -/
@[simp] theorem presentation_obj (g : G) (x : (P.piece g).carrier) :
    ((P.presentation a).ι g).obj x = (P.tag g).obj x := rfl

/-- Multiplication in the homogeneous category is precisely the supplied
bimodule product, including its action on maps. -/
theorem presentation_map {g h : G} {x x' : (P.piece g).carrier} {y y' : (P.piece h).carrier}
    (f : x ⟶ x') (r : y ⟶ y') :
    (P.comparisons a).reassociation.map ((P.tag g).map f) ((P.tag h).map r) =
      (P.tag (g*h)).map ((P.product g h).tensor.obj.toFunctor.map (f ×ₘ r)) :=
  P.products.map_single f r

end CatLib.PicardMultiplication
