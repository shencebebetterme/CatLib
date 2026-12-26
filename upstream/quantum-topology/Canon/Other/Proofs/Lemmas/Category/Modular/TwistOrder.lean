/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.BasedRing.RegularTrace
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
public import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
public import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # The order of a twist divides `D^(5/2)` -/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

open GrothendieckRing

omit [IsAlgClosed k] [Finite (SimpleClass C)] [RibbonCategory C] in
/-- The Grothendieck ring of a braided category is commutative. -/
theorem GrothendieckRing.mul_comm_of_braided (x y : GrothendieckRing k C) : x * y = y * x := by
  have key : LinearMap.mul ℤ (GrothendieckRing k C) =
      (LinearMap.mul ℤ (GrothendieckRing k C)).flip := by
    refine LinearMap.ext_basis (GrothendieckRing.basis k C) (GrothendieckRing.basis k C)
      fun s t => ?_
    simp only [LinearMap.mul_apply_apply, LinearMap.flip_apply, basis_mul_basis]
    exact classOf_congr k (β_ s.rep t.rep)
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

end Canon
