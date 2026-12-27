/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:30:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTriple
public import CatLib.TensorCategory.Module.BalancedLinearIso
public import CatLib.TensorCategory.Module.CentralProductInput

/-! # Equivalences of homogeneous multiplication systems

A family of bimodule equivalences `J_g` compares two systems of pairings by
balanced linear isomorphisms `J_(gh)(m ⊠ n) ≅ J_g(m) ⊠ J_h(n)`.
No associativity or unit constraint is assumed for this family.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    (P Q : PicardMultiplication k G C)

section
variable {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] (R : PicardMultiplication k G D)

/-- Component functors and natural product comparisons. The two systems
may be defined over different bases. -/
structure ProductMap where
  F (g : G) : (P.piece g).carrier ⥤ (R.piece g).carrier
  [additive (g : G) : (F g).Additive]
  [linear (g : G) : (F g).Linear k]
  [faithful (g : G) : (F g).Faithful]
  i (g h : G) : (P.product g h).tensor.obj.toFunctor ⋙ F (g*h) ≅
    (F g).prod (F h) ⋙ (R.product g h).tensor.obj.toFunctor

attribute [instance] ProductMap.additive ProductMap.linear ProductMap.faithful

namespace ProductMap
variable {P R} (j : P.ProductMap R)

/-- Component of the tensorator, directed from the image of a product to a product of images. -/
def app (g h : G) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (j.F (g*h)).obj ((P.product g h).tensor.obj.toFunctor.obj (m,n)) ≅
      (R.product g h).tensor.obj.toFunctor.obj ((j.F g).obj m,(j.F h).obj n) :=
  (j.i g h).app (m,n)

/-- Reindex a tensorator by an arbitrary equality of the output degree. -/
def appTo {g h l : G} (e : g*h = l) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (j.F l).obj ((P.multiplyTo e).obj (m,n)) ≅
      (R.multiplyTo e).obj ((j.F g).obj m,(j.F h).obj n) := by
  subst l
  exact j.app g h m n

/-- The associator square for the tensorator `j`, with both products and all degrees explicit. -/
abbrev Intertwines (b : P.Reassociation) (a : R.Reassociation) : Prop :=
  ∀ (g h l : G) (m : (P.piece g).carrier) (n : (P.piece h).carrier) (p : (P.piece l).carrier),
    (j.F (g*(h*l))).map ((b g h l).hom.app (m,n,p)) ≫
      (j.app g (h*l) m ((P.product h l).tensor.obj.toFunctor.obj (n,p))).hom ≫
      ((R.product g (h*l)).tensor.obj.second ((j.F g).obj m)).map (j.app h l n p).hom =
    (j.appTo (mul_assoc g h l) ((P.product g h).tensor.obj.toFunctor.obj (m,n)) p).hom ≫
      ((R.productTo (mul_assoc g h l)).tensor.obj.first ((j.F l).obj p)).map (j.app g h m n).hom ≫
        (a g h l).hom.app ((j.F g).obj m,(j.F h).obj n,(j.F l).obj p)

end ProductMap

end

/-- Bimodule equivalences on the pieces and balanced linear maps of the products. -/
structure ProductIso where
  J (g : G) : BimoduleCategoryEquivalence C C (P.piece g).carrier (Q.piece g).carrier
  i (g h : G) : (P.product g h).tensor.obj.postcompose (J (g*h)).functor.toFunctor ≅
    (Q.product g h).tensor.obj.precompose (J g).functor.asRight.toFunctor (J h).functor.toFunctor
  linear (g h : G) : BalancedBifunctor.IsLinearIso ((P.product g h).outer.postcompose (J (g*h)).functor)
    ((Q.product g h).outer.precompose (J g).functor (J h).functor) (i g h)

namespace ProductIso
variable {P Q}

/-- Build a comparison from the pointwise equivalence relation on changed pairings. -/
def ofEquivalent (J : ∀ g : G, BimoduleCategoryEquivalence C C (P.piece g).carrier (Q.piece g).carrier)
    (h : letI := fun g => (P.piece g).functor_linear (Q.piece g) (J g).functor
         ∀ g l, ((P.product g l).ofTargetEquivalence (J (g*l))).IsEquivalent
           ((Q.product g l).ofSourceEquivalence (J g) (J l))) : P.ProductIso Q where
  J := J
  i g l := (h g l).choose
  linear g l := (h g l).choose_spec

variable (j : P.ProductIso Q)

/-- The underlying functor on the component of degree `g`. -/
abbrev F (g : G) := (j.J g).functor.toFunctor

/-- Retain the functors and comparisons after forgetting the two lineators. -/
def toProductMap : P.ProductMap Q where
  F := j.F
  additive g := by
    let := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts (j.J g).toEquivalence.functor
    exact (j.J g).toEquivalence.functor.additive_of_preservesBinaryBiproducts
  linear g := (P.piece g).functor_linear (Q.piece g) (j.J g).functor
  faithful g := inferInstanceAs (j.J g).toEquivalence.functor.Faithful
  i g h := BalancedBifunctor.forget.mapIso (j.i g h)

abbrev app := j.toProductMap.app
abbrev appTo {g h l : G} (e : g*h = l) := j.toProductMap.appTo e
abbrev Intertwines := j.toProductMap.Intertwines

end ProductIso
end CatLib.PicardMultiplication
