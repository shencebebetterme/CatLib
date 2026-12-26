/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.IdempotentCompletion
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import CatLib.TwoCategory.Classification.Centre
public import CatLib.CategoryTheory.Bicategory.Presemisimple.EndSimple
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject
public import CatLib.TwoCategory.Classification.WittVertices.WordEval
public import CatLib.TensorCategory.SplitSimple
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
open CatLib
/-! # Strict functors out of a delooping -/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter CatLib.TwoCategory
  CatLib.TwoCategory.LinearTwoCat

namespace CatLib.HigherCategory.MultifusionClassification.WittVertices

variable {k : Type w} [Field k]

/-- Following a functor by one that equals the identity up to transport changes nothing. -/
theorem comp_heq_of_heq_id {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A] {x y x' y' : B}
    (P : A ⥤ (x ⟶ y)) {L : (x ⟶ y) ⥤ (x' ⟶ y')} (hx : x' = x) (hy : y' = y)
    (h : HEq L (𝟭 (x ⟶ y))) : HEq (P ⋙ L) P := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; exact heq_of_eq P.comp_id

section

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-- The braiding of the endomorphisms of a unit, inverted, is the interchange. -/
theorem interchange_endUnit_hom (u v : D.EndUnit i) :
    HEq (D.interchange u v).hom (β_ v u).inv :=
  ((D.tensorActions i).endUnitBraiding_hom u v).symm

/-- Evaluation of words carries the inverse braiding to the inverse braiding. -/
theorem eval_map_braiding_inv {C : Type u} [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] (F : C ⥤ D.EndUnit i) [F.Braided]
    (u v : SignedWord C) :
    HEq ((eval F).map (β_ v u).inv) (β_ ((eval F).obj v) ((eval F).obj u)).inv := by
  have e : (eval F).mapIso (β_ v u) = eqToIso (evalObj_append F _ _) ≪≫
      β_ _ _ ≪≫ eqToIso (evalObj_append F _ _).symm :=
    Iso.ext (eval_map_braiding F v u)
  refine (heq_of_eq (congrArg Iso.inv e)).trans ?_
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end

variable {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [CatLib.AdmitsFusion k C] [BraidedCategory C]
  {D : LinearGrayCat.{w, u} k (Fin 1)} (F : C ⥤ D.EndUnit 0) [F.Braided] [F.Additive]
  [F.Linear k]

end CatLib.HigherCategory.MultifusionClassification.WittVertices
