/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.IdempotentCompletion
public import Canon.CategoryTheory.Linear.FiniteSemisimple
public import Canon.HigherFusion.FusionTwo.Classification.Centre
public import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
public import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
public import Canon.Lemmas.ShortProofs.WittVertices.WordEval
public import Canon.Lemmas.TensorCat.SplitSimple
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
/-! # Strict functors out of a delooping -/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat

namespace ShortProofs.HigherFusion.WittVertices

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
  ((D.grayMonoid i).endUnitBraiding_hom u v).symm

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
  [RightRigidCategory C] [TensorCat.IsFusion k C] [BraidedCategory C]
  {D : LinearGrayCat.{w, u} k (Fin 1)} (F : C ⥤ D.EndUnit 0) [F.Braided] [F.Additive]
  [F.Linear k]

end ShortProofs.HigherFusion.WittVertices
