/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.BigOperators.Finprod
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Pivotal.SquaredNorm
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.UnitScalar

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Global dimension of a fusion category

The summands are the squared norms of simple objects defined in
`CatLib.TensorCategory.Pivotal.SquaredNorm`. The total definition also
allows a statement before a fusion structure has been established.
-/
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory

universe w v u
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

open Classical in
/-- The global dimension (categorical dimension) of a fusion category `C` over `k`: the sum
over the isomorphism classes of simple objects of the squared norm of a representative.

See more: dgno-braided-fusion-i p.9
Convention: the value is `0` when `C` is not a fusion category over `k`; for a fusion category the sum is finite, and over an algebraically closed field every summand is the scalar `d₊ d₋` of any isomorphism of the representative with its double dual. -/
noncomputable def globalDim : k :=
  if _ : AdmitsFusion k C then ∑ᶠ a : SimpleClass C, squaredNorm k a.rep else 0

/-- The global dimension of a fusion category is the sum of the squared norms of the
representatives of the classes of simple objects. -/
theorem globalDim_eq_finsum [AdmitsFusion k C] :
    globalDim k C = ∑ᶠ a : SimpleClass C, squaredNorm k a.rep := by
  unfold globalDim
  exact dite_eq_left ‹AdmitsFusion k C›

end CatLib.TensorCategory


namespace CatLib.FusionCategory
universe w v u
open CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [IsFusionCategory k C]

/-- Evaluate the global dimension using a finite enumeration of simple classes. -/
theorem globalDim_eq_sum_squaredNorm [Fintype (SimpleClass C)] :
    TensorCategory.globalDim k C = ∑ s : SimpleClass C, squaredNorm k s.rep := by
  let := AdmitsFusion.ofExisting k C
  rw [TensorCategory.globalDim_eq_finsum, finsum_eq_sum_of_fintype]

end CatLib.FusionCategory
