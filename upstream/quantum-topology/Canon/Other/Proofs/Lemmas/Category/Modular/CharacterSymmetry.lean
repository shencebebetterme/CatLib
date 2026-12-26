/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact

@[expose] public section
/-! # Symmetry of the character table and Galois fixed rows -/

open CategoryTheory MonoidalCategory Module

universe w v u

noncomputable section

namespace Canon

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

open GrothendieckRing (basis)

omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonCategory C]
  [Finite (SimpleClass C)] in
/-- The class of the unit is the one of the Grothendieck ring. -/
theorem basis_unitClass_eq_one : basis k C (unitClass k C) = 1 := by
  rw [← GrothendieckRing.classOf_rep k (unitClass k C), GrothendieckRing.one_eq_classOf]
  exact GrothendieckRing.classOf_congr k (nonempty_unitClass_iso (k := k)).some

omit [CharZero k] [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- The unit class is its own dual. -/
theorem dualClass_unitClass_eq : GrothendieckRing.dualClass k (unitClass k C) = unitClass k C := by
  have h' := multiplicity_unitClass (k := k) (unitClass k C) (unitClass k C)
  rw [multiplicity_congr k
    (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ (nonempty_unitClass_iso (k := k)).some) ≪≫
      λ_ (𝟙_ C) ≪≫ (nonempty_unitClass_iso (k := k)).some.symm),
    multiplicity_simple] at h'
  by_contra hne
  simp [hne] at h'

omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonCategory C] in
/-- A product of basis elements has the multiplicities as coefficients. -/
theorem basis_mul_basis_eq_sum (X Y : SimpleClass C) :
    basis k C X * basis k C Y = ∑ W, (multiplicity k (X.rep ⊗ Y.rep) W : ℤ) • basis k C W := by
  rw [GrothendieckRing.basis_mul_basis]
  conv_lhs => rw [← (basis k C).sum_repr (GrothendieckRing.classOf k (X.rep ⊗ Y.rep))]
  exact Finset.sum_congr rfl fun W _ => by rw [GrothendieckRing.repr_classOf]

omit [CharZero k] [IsAlgClosed k] [RibbonCategory C] [Finite (SimpleClass C)] in
/-- In a braided category the multiplicities of a product do not depend on the order. -/
theorem multiplicity_tensor_comm (X Y W : SimpleClass C) :
    multiplicity k (X.rep ⊗ Y.rep) W = multiplicity k (Y.rep ⊗ X.rep) W :=
  congrFun (multiplicity_congr k (β_ X.rep Y.rep)) W

end Canon

end
