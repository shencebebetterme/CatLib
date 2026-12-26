/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Center.QuantumDouble
public import Canon.Other.Proofs.Category.Fusion.Subcategory
public import Canon.Other.Proofs.Category.TensorPower
public import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
public import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
public import Canon.Other.Proofs.Lemmas.Category.HomTrace
public import Canon.Other.Proofs.Lemmas.Category.Modular.CentralizingEmbeddings
public import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
public import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
public import Canon.Other.Proofs.Lemmas.Category.Split.Abelian
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Multifunctor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.NoncommRing

@[expose] public section
/-! # The rank of the centre of a ribbon fusion category is bounded by the rank -/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] [BraidedCategory C]

omit [MonoidalPreadditive C] [RigidCategory C] in
/-- An object whose images by the braiding and by the inverse braiding are isomorphic is
transparent, when it is simple. -/
theorem muegerCentre_of_iso_ofBraidedInv {X Y : C} [Simple X]
    (e : (ofBraided C).obj X ≅ (ofBraidedInv C).obj Y) : muegerCentre C X := by
  rw [muegerCentre_iff]
  intro U
  obtain ⟨f, hf, hfiso⟩ : ∃ f : X ⟶ Y,
      f ▷ U ≫ (β_ U Y).inv = (β_ X U).hom ≫ U ◁ f ∧ IsIso f :=
    ⟨e.hom.f, e.hom.comm U, ((forget C).mapIso e).isIso_hom⟩
  rw [Centralizes, ← cancel_mono (f ▷ U), Category.assoc, Category.id_comp,
    ← BraidedCategory.braiding_naturality_right, ← Category.assoc, ← hf, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Canon.DrinfeldCenter
