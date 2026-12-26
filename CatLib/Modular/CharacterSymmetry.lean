/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.FusionSupport
public import CatLib.Modular.Balancing
public import CatLib.Modular.Integrality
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
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-! # Symmetry of the character table and Galois fixed rows -/

open CategoryTheory MonoidalCategory Module

universe w v u

noncomputable section

namespace CatLib.FusionCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]


omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonStructure C]
  [Finite (SimpleClass C)] in
/-- The class of the unit is the one of the Grothendieck ring. -/
theorem basis_unitClass_eq_one : CatLib.GrothendieckRing.compositionBasis (C := C) k (SimpleClass.unit C k) = 1 := by
  rw [GrothendieckRing.compositionBasis_apply,
    GrothendieckRing.of_iso (nonempty_unitClass_iso (k := k)).some, GrothendieckRing.of_unit]

omit [CharZero k] [IsAlgClosed k] [BraidedCategory C] [RibbonStructure C] in
/-- A product of basis elements has the multiplicities as coefficients. -/
theorem basis_mul_basis_eq_sum (X Y : SimpleClass C) :
    CatLib.GrothendieckRing.compositionBasis (C := C) k X * CatLib.GrothendieckRing.compositionBasis (C := C) k Y = ∑ W, (LocallyFinite.multiplicity k (X.rep ⊗ Y.rep) W : ℤ) • CatLib.GrothendieckRing.compositionBasis (C := C) k W := by
  rw [GrothendieckRing.compositionBasis_apply, GrothendieckRing.compositionBasis_apply,
    ← GrothendieckRing.of_tensor]
  conv_lhs => rw [← (CatLib.GrothendieckRing.compositionBasis k).sum_repr (GrothendieckRing.of (X.rep ⊗ Y.rep))]
  exact Finset.sum_congr rfl fun W _ => by rw [GrothendieckRing.compositionBasis_repr_of]

omit [CharZero k] [IsAlgClosed k] [RibbonStructure C] [Finite (SimpleClass C)] in
/-- In a braided category the multiplicities of a product do not depend on the order. -/
theorem multiplicity_tensor_comm (X Y W : SimpleClass C) :
    LocallyFinite.multiplicity k (X.rep ⊗ Y.rep) W = LocallyFinite.multiplicity k (Y.rep ⊗ X.rep) W :=
  congrFun (LocallyFinite.multiplicity_congr k (β_ X.rep Y.rep)) W

end CatLib.FusionCategory

end
