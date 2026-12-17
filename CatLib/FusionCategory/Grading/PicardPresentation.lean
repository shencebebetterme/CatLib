/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:40:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardMultiplication
public import CatLib.FusionCategory.Grading.CocycleTwist

/-! # Homogeneous presentations of bimodule multiplications

The component functors `J_g : M_g ⥤ H` identify the graded pieces of `H`
with the given finite semisimple bimodules. A natural comparison identifies
each image of the relative product functor with the given tensor bifunctor
on the two pieces. This requires no pentagon on `H`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {H B : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] [Category.{u} B] [FusionCategory k B]
  {A : TensorReassociation H}

/-- The bifunctor underlying the chosen reassociation, without a pentagon. -/
def TensorReassociation.bifunctor {C : Type*} [Category* C] (R : TensorReassociation C) :
    C × C ⥤ C where
  obj X := R.tensor X.1 X.2
  map f := R.map f.1 f.2
  map_id X := R.map_id X.1 X.2
  map_comp f g := (R.map_comp f.1 f.2 g.1 g.2).symm

namespace PicardMultiplication
variable (P : PicardMultiplication k G B) (D : A.GradedStructure k G)

/-- The actual linear equivalences from `M_g` to the pieces of `H`. -/
structure Charts where
  equiv (g : G) : (P.piece g).carrier ≌ (GradedAdjoints.fiber D.grade g).FullSubcategory
  [additive (g : G) : (equiv g).functor.Additive]
  [linear (g : G) : (equiv g).functor.Linear k]

attribute [instance] Charts.additive Charts.linear

variable {P D}

/-- Each fiber now has its finite semisimple model supplied by the bimodule. -/
def Charts.model (F : P.Charts D) (g : G) :
    GradedAdjoints.FiniteModel.{u,u+1} k (GradedAdjoints.fiber D.grade g).FullSubcategory where
  A := (P.piece g).carrier
  ss := (P.piece g).semisimple
  equiv := F.equiv g

/-- The inclusion of one input bimodule category in the homogeneous union. -/
abbrev Charts.ι (F : P.Charts D) (g : G) : (P.piece g).carrier ⥤ H :=
  (F.equiv g).functor ⋙ (GradedAdjoints.fiber D.grade g).ι

theorem Charts.degree (F : P.Charts D) (g : G) (X : (P.piece g).carrier) :
    D.grade ((F.ι g).obj X) = g :=
  ((F.equiv g).functor.obj X).property

/-- Every homogeneous `X` is isomorphic to an object of the specified piece. -/
theorem Charts.exhaustive (F : P.Charts D) (g : G) (X : H) (e : D.grade X = g) :
    (F.ι g).essImage X := by
  let m : (GradedAdjoints.fiber D.grade g).FullSubcategory := ⟨X,e⟩
  exact ⟨(F.equiv g).inverse.obj m,⟨(GradedAdjoints.fiber D.grade g).ι.mapIso
    ((F.equiv g).counitIso.app m)⟩⟩

variable (P D)

/-- A presentation identifies `J_(gh)(m ⊠ n)` with `J_g(m) ⊗ J_h(n)`
naturally in both variables, before scalar correction of the associator. -/
structure Presentation extends P.Charts D where
  multiplication (g h : G) :
    (P.product g h).tensor.obj.toFunctor ⋙ toCharts.ι (g*h) ≅
      ((toCharts.ι g).prod (toCharts.ι h)) ⋙ A.bifunctor

namespace Presentation
variable {P D} (F : P.Presentation D)

/-- Reindex the comparison, in particular to the specified neutral piece
when the two degrees multiply to one. -/
def multiplicationTo {g h l : G} (e : g*h = l) :
    (P.productTo e).tensor.obj.toFunctor ⋙ F.ι l ≅
      ((F.ι g).prod (F.ι h)) ⋙ A.bifunctor := by
  subst l
  exact F.multiplication g h

end Presentation
end PicardMultiplication

namespace FusionGrading
variable [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory

/-- On the tagged objects of an actual grading, the multiplication comparison
is the identity on the underlying objects `m ⊗ n` and maps `f ⊗ₘ g`. -/
def picardPresentation : (γ.picardMultiplication hf).Presentation (γ.homogeneousGrading hf) where
  equiv g := (γ.taggedInclusion g).asEquivalence
  additive g := inferInstanceAs (γ.taggedInclusion g).Additive
  linear g := inferInstanceAs ((γ.taggedInclusion g).Linear k)
  multiplication _ _ := Iso.refl _

end FusionGrading
end CatLib
