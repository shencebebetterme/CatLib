/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:34:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardProductIso
public import CatLib.FusionCategory.Grading.PicardObstruction
public import CatLib.CategoryTheory.Linear.OrthogonalFunctor
public import CatLib.TensorCategory.Extension.ComparisonDefect

/-!
# Changes of products on homogeneous objects

Bimodule equivalences `J_g` and balanced tensorators assemble into a
faithful degree-preserving functor. If the tensorators intertwine the
reassociations, they preserve the scalar of every pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A strong tensor comparison may be specified by its inverse tensorators. -/
def TensorReassociation.Comparison.ofOplax {C H : Type*} [Category* C] [Category* H]
    {A : TensorReassociation C} {D : TensorReassociation H} {F : C ⥤ H}
    (j : ∀ X Y, F.obj (A.tensor X Y) ≅ D.tensor (F.obj X) (F.obj Y))
    (naturality : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
      F.map (A.map f g) ≫ (j X' Y').hom = (j X Y).hom ≫ D.map (F.map f) (F.map g))
    (compatibility : ∀ X Y Z,
      F.map (A.α X Y Z) ≫ (j X (A.tensor Y Z)).hom ≫ D.left (F.obj X) (j Y Z).hom =
        (j (A.tensor X Y) Z).hom ≫ D.right (j X Y).hom (F.obj Z) ≫ D.α (F.obj X) (F.obj Y) (F.obj Z)) :
    A.Comparison D F where
  μ X Y := (j X Y).symm
  natural f g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (naturality f g).symm
  assoc X Y Z := by
    let i := (D.tensorRight (F.obj Z)).mapIso (j X Y)
    let l := (D.tensorLeft (F.obj X)).mapIso (j Y Z)
    change i.inv ≫ (j (A.tensor X Y) Z).inv ≫ F.map (A.α X Y Z) =
      D.α (F.obj X) (F.obj Y) (F.obj Z) ≫ l.inv ≫ (j X (A.tensor Y Z)).inv
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq]
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv, Iso.eq_comp_inv]
    simp only [Category.assoc]
    exact compatibility X Y Z

namespace PicardMultiplication.ProductMap
universe u
variable {k G : Type u} [Field k] [Group G] {B C : Type (u+1)} [Category.{u} B] [Category.{u} C]
    [FusionCategory k B] [FusionCategory k C] {P : PicardMultiplication k G B}
    {Q : PicardMultiplication k G C} (j : P.ProductMap Q)

/-- The piecewise functor `J` on the orthogonal sums. -/
abbrev total : P.Homogeneous ⥤ Q.Homogeneous :=
  OrthogonalSum.fold (D := fun g => (P.piece g).carrier) fun g => j.F g ⋙ Q.tag g

theorem total_map {g : G} {x y : (P.piece g).carrier} (f : x ⟶ y) :
    j.total.map ((P.tag g).map f) = (Q.tag g).map ((j.F g).map f) :=
  OrthogonalSum.fold_map (D := fun g => (P.piece g).carrier) (fun i => j.F i ⋙ Q.tag i) f

/-- The tensorator in the direction `J(X ⊗ Y) ≅ J(X) ⊗ J(Y)`. -/
def tensorator (X Y : P.Homogeneous) :
    j.total.obj (P.products.obj X Y) ≅ Q.products.obj (j.total.obj X) (j.total.obj Y) :=
  (Q.tag _).mapIso (j.app X.degree Y.degree X.obj Y.obj)

variable (b : P.Reassociation) (a : Q.Reassociation)
local notation "S" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons b)
local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (Q.comparisons a)

theorem tensorator_natural {X X' Y Y' : P.Homogeneous} (f : X ⟶ X') (r : Y ⟶ Y') :
    j.total.map ((S).map f r) ≫ (j.tensorator X' Y').hom =
      (j.tensorator X Y).hom ≫ (T).map (j.total.map f) (j.total.map r) := by
  induction f using OrthogonalSum.hom_induction with
  | zero => rw [(P.homogeneousGrading b).map_zero_left, Functor.map_zero, Functor.map_zero,
      (Q.homogeneousGrading a).map_zero_left, zero_comp, comp_zero]
  | @single g x x' f =>
    induction r using OrthogonalSum.hom_induction with
    | zero => rw [(P.homogeneousGrading b).map_zero_right, Functor.map_zero, Functor.map_zero,
        (Q.homogeneousGrading a).map_zero_right, zero_comp, comp_zero]
    | @single h y y' r =>
      erw [P.presentation_map b f r, j.total_map, j.total_map f, j.total_map r,
        Q.presentation_map a ((j.F g).map f) ((j.F h).map r)]
      have w := (j.i g h).hom.naturality (f ×ₘ r)
      exact ((Q.tag _).map_comp _ _).symm.trans
        ((congrArg (Q.tag (g*h)).map w).trans ((Q.tag _).map_comp _ _))

/-- Tensorators commute with relabelling a product by `g*h = l`. -/
@[reassoc] theorem tensorator_relabel {g h l : G} (e : g*h = l)
    (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    (j.tensorator ((P.tag g).obj x) ((P.tag h).obj y)).hom ≫
      (Q.tagProductIso e).hom.app ((j.F g).obj x,(j.F h).obj y) =
    j.total.map ((P.tagProductIso e).hom.app (x,y)) ≫
      (Q.tag l).map (j.appTo e x y).hom := by
  subst l
  simp only [tagProductIso, Iso.refl_hom, NatTrans.id_app]
  erw [j.total.map_id, Category.id_comp, Category.comp_id]
  rfl

theorem tensorator_compat (w : j.Intertwines b a) (X Y Z : P.Homogeneous) :
    j.total.map ((S).α X Y Z) ≫ (j.tensorator X ((S).tensor Y Z)).hom ≫
      (T).left (j.total.obj X) (j.tensorator Y Z).hom =
    (j.tensorator ((S).tensor X Y) Z).hom ≫
      (T).right (j.tensorator X Y).hom (j.total.obj Z) ≫
        (T).α (j.total.obj X) (j.total.obj Y) (j.total.obj Z) := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let p := mul_assoc g h l
  let r := (P.product g h).tensor.obj.toFunctor.obj (x,y)
  have q := congrArg (Q.tag (g*(h*l))).map (w g h l x y z)
  simp only [Functor.map_comp] at q
  erw [P.tag_reassociate b x y z, j.total.map_comp, j.total_map,
    Q.tag_reassociate a ((j.F g).obj x) ((j.F h).obj y) ((j.F l).obj z),
    Q.tag_right_relabel_assoc a p (j.app g h x y).hom ((j.F l).obj z),
    j.tensorator_relabel_assoc p r z, Q.tag_left a ((j.F g).obj x) (j.app h l y z).hom,
    Category.assoc]
  exact congrArg (_ ≫ ·) q

/-- The comparison between the two reassociations on homogeneous objects. -/
def comparison (w : j.Intertwines b a) : (S).Comparison (T) j.total :=
  .ofOplax j.tensorator (j.tensorator_natural b a) (j.tensorator_compat b a w)

end PicardMultiplication.ProductMap

namespace PicardMultiplication.ProductIso
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P Q : PicardMultiplication k G B} (j : P.ProductIso Q)

instance functorLinear (g : G) : (j.F g).Linear k :=
  j.toProductMap.linear g

instance additive (g : G) : (j.F g).Additive := j.toProductMap.additive g

instance faithful (g : G) : (j.F g).Faithful :=
  j.toProductMap.faithful g

/-- The piecewise functor `J` on the orthogonal sums. -/
abbrev total : P.Homogeneous ⥤ Q.Homogeneous :=
  j.toProductMap.total

theorem total_map {g : G} {x y : (P.piece g).carrier} (f : x ⟶ y) :
    j.total.map ((P.tag g).map f) = (Q.tag g).map ((j.F g).map f) :=
  j.toProductMap.total_map f

/-- The tensorator in the direction `J(X ⊗ Y) ≅ J(X) ⊗ J(Y)`. -/
def tensorator (X Y : P.Homogeneous) :
    j.total.obj (P.products.obj X Y) ≅ Q.products.obj (j.total.obj X) (j.total.obj Y) :=
  j.toProductMap.tensorator X Y

variable (b : P.Reassociation) (a : Q.Reassociation)
local notation "S" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons b)
local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (Q.comparisons a)

theorem tensorator_natural {X X' Y Y' : P.Homogeneous} (f : X ⟶ X') (r : Y ⟶ Y') :
    j.total.map ((S).map f r) ≫ (j.tensorator X' Y').hom =
      (j.tensorator X Y).hom ≫ (T).map (j.total.map f) (j.total.map r) := by
  exact j.toProductMap.tensorator_natural b a f r

/-- Tensorators commute with relabelling a product by `g*h = l`. -/
@[reassoc] theorem tensorator_relabel {g h l : G} (e : g*h = l)
    (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    (j.tensorator ((P.tag g).obj x) ((P.tag h).obj y)).hom ≫
      (Q.tagProductIso e).hom.app ((j.F g).obj x,(j.F h).obj y) =
    j.total.map ((P.tagProductIso e).hom.app (x,y)) ≫
      (Q.tag l).map (j.appTo e x y).hom := by
  exact j.toProductMap.tensorator_relabel e x y

theorem tensorator_compat (w : j.Intertwines b a) (X Y Z : P.Homogeneous) :
    j.total.map ((S).α X Y Z) ≫ (j.tensorator X ((S).tensor Y Z)).hom ≫
      (T).left (j.total.obj X) (j.tensorator Y Z).hom =
    (j.tensorator ((S).tensor X Y) Z).hom ≫
      (T).right (j.tensorator X Y).hom (j.total.obj Z) ≫
        (T).α (j.total.obj X) (j.total.obj Y) (j.total.obj Z) := by
  exact j.toProductMap.tensorator_compat b a w X Y Z

/-- The comparison between the two reassociations on homogeneous objects. -/
def comparison (w : j.Intertwines b a) : (S).Comparison (T) j.total :=
  j.toProductMap.comparison b a w

/-- Intertwined balanced reassociations have the same scalar pentagon defect. -/
theorem obstruction₄_eq {b : P.Reassociation} {a : Q.Reassociation}
    (w : j.Intertwines b a) (hb : P.CompatibleReassociation b) (ha : Q.CompatibleReassociation a) :
    P.obstruction₄ hb.hasReassociation = Q.obstruction₄ ha.hasReassociation := by
  rw [PicardMultiplication.obstruction₄_eq _ hb, PicardMultiplication.obstruction₄_eq _ ha]
  exact (j.comparison b a w).obstruction₄_eq (fun _ => rfl) hb.hasDefect ha.hasDefect

end PicardMultiplication.ProductIso
end CatLib
