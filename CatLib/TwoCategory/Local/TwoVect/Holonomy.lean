/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:48 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Bicategory
public import CatLib.TwoCategory.TwoVect.Module.Bicategory
public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Basic

/-! # Local modules of braided algebras in 2Vect

A holonomy is an invertible 2-cell on the actual Deligne action 1-cell.
Its coherence diagrams are evaluated on pure tensors. Full faithfulness
of Deligne restriction and the comparison of left and right action laws
give a bijection between holonomies and module braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : TwoVect.{u,u+1} k}

namespace InternalModule
variable [MonoidalCategory A.carrier] (P : InternalModule A)

/-- Conjugate automorphisms by a comparison isomorphism. -/
def conjugateIso {D : Type*} [Category* D] {x y : D} (i : x ≅ y) :
    (y ≅ y) ≃ (x ≅ x) where
  toFun f := i ≪≫ f ≪≫ i.symm
  invFun g := i.symm ≪≫ g ≪≫ i
  left_inv f := by simp
  right_inv g := by simp

/-- Currying and uncurrying do not change the action at any pure tensor. -/
def pairComparison : actionPairs A.carrier P.external.carrier ≅
    (deligne A P.space).tensor.obj ⋙ P.act.obj :=
  Functor.currying.counitIso.app ((deligne A P.space).tensor.obj ⋙ P.act.obj)

/-- Restrict an automorphism of the Deligne action to pairs. The inverse
extends the action automorphism uniquely along the universal functor. -/
def automorphismEquiv : (P.act ≅ P.act) ≃ ActionIso A.carrier P.external.carrier :=
  let E := tensorHomEquivalence A P.space P.space
  let B := rightExactBilinear k A.carrier P.space.carrier P.space.carrier
  E.fullyFaithfulFunctor.isoEquiv.trans
    (B.fullyFaithfulι.isoEquiv.trans (conjugateIso P.pairComparison))

theorem automorphism_app (t : P.act ≅ P.act) (X : A) (m : P.external) :
    (P.automorphismEquiv t).hom.app (X,m) =
      t.hom.hom.app ((deligne A P.space).tensor.obj.obj (X,m)) := by
  change 𝟙 _ ≫ t.hom.hom.app ((deligne A P.space).tensor.obj.obj (X,m)) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

variable [BraidedCategory A.carrier]

/-- An actual invertible 2-cell on `A ⊠ M ⟶ M` obeying the holonomy
equations in the induced right presentation of the action. -/
def Holonomy := {t : P.act ≅ P.act // (P.automorphismEquiv t).HolonomyLaws}

/-- The full spaces of choices of holonomy and of module braiding agree. -/
def holonomyEquiv : P.Holonomy ≃ ModuleBraiding A.carrier P.external.carrier :=
  (P.automorphismEquiv.subtypeEquiv (p := fun t => (P.automorphismEquiv t).HolonomyLaws)
    (q := ActionIso.HolonomyLaws) (fun _ => Iff.rfl)).trans
    (actionBraidingEquiv A.carrier P.external.carrier)

end InternalModule

/-- A local module is an internal action with an invertible holonomy 2-cell. -/
structure LocalModule (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] where
  base : InternalModule A
  holonomy : base.Holonomy

namespace LocalModule
variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- Restrict to pure tensors and convert the holonomy diagrams to
the left module braiding diagrams. -/
def external (P : LocalModule A) : BraidedModCat.{u,u+1} k A.carrier :=
  ⟨P.base.external, P.base.holonomyEquiv P.holonomy⟩

theorem external_σ (P : LocalModule A) (X : A) (m : P.base.external) :
    P.external.σ X m =
      P.holonomy.val.hom.hom.app ((deligne A P.base.space).tensor.obj.obj (X,m)) :=
  P.base.automorphism_app _ _ _

/-- Local 1-cells are module functors preserving the action 2-cell
on every pair. Their 2-cells are module natural transformations. -/
instance bicategory : Bicategory (LocalModule A) :=
  inducedBicategory (external (A := A))

/-- The comparison with braided module categories acts identically
on the categories of compatible functors. -/
def restrict (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier] [BraidedCategory A.carrier] :
    StrictPseudofunctor (LocalModule A) (BraidedModCat.{u,u+1} k A.carrier) :=
  inducedProjection (external (A := A))

end LocalModule

/-- Local modules over a specified multiplication 1-cell and braiding
2-cell, with the induced monoidal and braided structures on pure tensors. -/
abbrev AlgebraObject.LocalModules (R : AlgebraObject k) (b : R.Braiding) :=
  letI := R.braidingEquiv b
  LocalModule R.toMonoidal.base

end CatLib.TwoCategory.TwoVect
