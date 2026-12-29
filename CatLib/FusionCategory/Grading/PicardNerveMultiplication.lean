/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:05:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveFrame
public import CatLib.CategoryTheory.Monoidal.FourthPullback
public import CatLib.FusionCategory.Grading.PicardObstruction

/-! # From a section of the nerve to a Picard multiplication
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.NerveFrame

open CategoryTheory MonoidalCategory Limits MonoidalSimplex
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M : Type*} [Category* M] [MonoidalCategory M]
    {P : BrauerPicardFrame k C M}

open Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option maxRecDepth 5200
section
variable {G : Type*} [Group G] (D : Discrete G ⥤ M) [D.Monoidal]

/-- A triangle in the image of the group nerve. -/
abbrev actionTriangle {a b c : G} (p : a*b = c) :
    D.obj (Discrete.mk a) ⊗ D.obj (Discrete.mk b) ⟶ D.obj (Discrete.mk c) :=
  μ D _ _ ≫ D.map (Discrete.eqToHom' p)

theorem actionTriangle_id (a b : G) :
    actionTriangle D (rfl : a*b = a*b) = μ D (Discrete.mk a) (Discrete.mk b) :=
  (congrArg (μ D (Discrete.mk a) (Discrete.mk b) ≫ ·) (D.map_id (Discrete.mk (a*b)))).trans
    (Category.comp_id _)

end

variable {G : Type u} [Group G] (D : Discrete G ⥤ M) [D.Monoidal]
    (one : P.piece (D.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C)

/-- The homogeneous multiplication induced by restricting a two-skeleton.
We keep the identity relabelling in each product to make the comparison
with arbitrary triangles of the group nerve definitional on reflexivity. -/
def multiplication (P : BrauerPicardFrame k C M) (D : Discrete G ⥤ M) [D.Monoidal]
    (one : P.piece (D.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C) :
    PicardMultiplication k G C where
  piece g := P.piece (D.obj (Discrete.mk g))
  one := one
  product g h := P.pairing (actionTriangle D (rfl : g*h = g*h))

local notation "Q" => P.multiplication D one

theorem productTo_eq {a b c : G} (p : a*b = c) :
    (Q).productTo p = P.pairing (actionTriangle D p) := by
  subst c
  rfl

/-- On tagged objects the product comparison is just relabelling. -/
def tagProduct {a b c : G} (p : a*b = c) :
    (Q).products.functor a b ≅
      (P.pairing (actionTriangle D p)).tensor.obj.toFunctor ⋙ (Q).tag c := by
  subst c
  exact Iso.refl _

namespace Section
variable (s : P.Section)

/-- The restriction of a section to any tetrahedron in the group nerve. -/
def actionFiller {a b c l r t : G} (p : a*b = l) (q : l*c = t) (w : b*c = r) (z : a*r = t) :
    P.Filler (actionTriangle D p) (actionTriangle D q) (actionTriangle D w) (actionTriangle D z) :=
  s.fill _ _ _ _ (map_associative_square D _ _ _ _ (Subsingleton.elim _ _))

variable {D one}

abbrev Triple (V : PicardMultiplication k G C) (a b c : G)
    (U : BimoduleTensorProduct.{u,u+1} k C C C (V.piece (a*b)).carrier
      (V.piece c).carrier (V.piece (a*(b*c))).carrier) :=
  {α : (V.product a b).tensor.obj.tripleLeft U.tensor.obj ≅ V.tripleRight a b c //
    BalancedBifunctor.IsReassociation (V.product a b).outer U.outer (V.product b c).outer
      (V.product a (b*c)).outer α}

variable (D one) in
def triple (a b c : G) : Triple Q a b c ((Q).productTo (mul_assoc a b c)) :=
  (productTo_eq D one (mul_assoc a b c)).symm ▸
    (show Triple Q a b c (P.pairing (actionTriangle D (mul_assoc a b c))) from
      s.actionFiller D rfl (mul_assoc a b c) rfl rfl)

variable (D one)

/-- The native reassociation on the restricted action. -/
def reassociation : (Q).Reassociation := fun a b c => (s.triple D one a b c).val

theorem compatible : (Q).CompatibleReassociation (s.reassociation D one) :=
  fun a b c => (s.triple D one a b c).property

omit [IsAlgClosed k] [CharZero k] in
private theorem tag_transport (V : PicardMultiplication k G C) (a b c : G)
    (U : BimoduleTensorProduct.{u,u+1} k C C C (V.piece (a*b)).carrier
      (V.piece c).carrier (V.piece (a*(b*c))).carrier)
    (e : V.productTo (mul_assoc a b c) = U) (w : Triple V a b c U)
    (x : (V.piece a).carrier) (y : (V.piece b).carrier) (z : (V.piece c).carrier) :
    let T := V.tag (a*(b*c))
    let m := (V.product a b).tensor.obj.toFunctor.obj (x,y)
    (V.tagProductIso (mul_assoc a b c)).hom.app (m,z) ≫
      T.map ((show Triple V a b c (V.productTo (mul_assoc a b c)) from e.symm ▸ w).val.hom.app (x,y,z)) =
      (show V.products.functor (a*b) c ≅ U.tensor.obj.toFunctor ⋙ T from
        e ▸ V.tagProductIso (mul_assoc a b c)).hom.app (m,z) ≫ T.map (w.val.hom.app (x,y,z)) := by
  subst U
  rfl

private theorem tag_transport_eq {a b c : G} (p : a*b = c) :
    (show (Q).products.functor a b ≅
          (P.pairing (actionTriangle D p)).tensor.obj.toFunctor ⋙ (Q).tag c from
        productTo_eq D one p ▸ (Q).tagProductIso p) = tagProduct D one p := by
  subst c
  rfl

local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (PicardMultiplication.comparisons Q (s.reassociation D one))
local notation "incl" a:max => PicardMultiplication.tag Q a

/-- Comparison of the original tetrahedron with reassociation of the
corresponding homogeneous objects. The left product is relabelled along
associativity of the three degrees. -/
theorem tag_reassociate (a b c : G)
    (x : ((Q).piece a).carrier) (y : ((Q).piece b).carrier) (z : ((Q).piece c).carrier) :
    (T).α ((incl a).obj x) ((incl b).obj y) ((incl c).obj z) =
      (tagProduct D one (mul_assoc a b c)).hom.app
        (((Q).product a b).tensor.obj.toFunctor.obj (x,y),z) ≫
      (incl (a*(b*c))).map ((s.actionFiller D rfl (mul_assoc a b c) rfl rfl).val.hom.app (x,y,z)) := by
  rw [← tag_transport_eq]
  exact tag_transport Q a b c _ (productTo_eq D one (mul_assoc a b c))
    (s.actionFiller D rfl (mul_assoc a b c) rfl rfl) x y z

end Section

end CatLib.CategoricalGroup.NerveFrame
