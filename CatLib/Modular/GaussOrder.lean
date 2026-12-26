/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Balancing
public import CatLib.Modular.MuegerCriterion
public import CatLib.Modular.Orthogonality
public import CatLib.TwoCategory.StateSum.FusionCategory
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-! # The normalised Gauss sum is a root of unity -/

open CategoryTheory MonoidalCategory Matrix

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C] [Finite (SimpleClass C)]

section Modular

variable (hS : IsUnit (sMatrix k C))

include hS

/-- The dual of the first index may be moved to the second. -/
lemma sMatrix_dualClass_left (X Y : SimpleClass C) :
    sMatrix k C (SimpleClass.dual k X) Y =
      sMatrix k C X (SimpleClass.dual k Y) := by
  classical
  have h := congrFun (congrFun
    (mul_assoc (sMatrix k C) (sMatrix k C) (sMatrix k C)) X) Y
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, sum_sMatrix_mul_sMatrix hS] at h
  have e : ∀ Z : SimpleClass C,
      (SimpleClass.dual k Z = Y) = (SimpleClass.dual k Y = Z) := fun Z =>
    propext (SimpleClass.dual_eq_comm k Z Y)
  simp only [e, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  refine mul_left_cancel₀ (sphericalDim_ne_zero_of_isUnit_sMatrix hS) ?_
  rw [h, mul_comm]

end Modular

end CatLib.FusionCategory
