/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite tensor categories and finite bimodule categories between them, as bundled objects:
the objects and the 1-morphisms of the 3-category of finite tensor categories.
-/
public import CatLib.TensorCategory.RigidBilinear
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Bimodule

@[expose] public section
open CatLib
/-! # Finite tensor categories and finite bimodule categories -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

set_option linter.checkUnivs false in
/-- A finite tensor category over a field `k`: a `k`-linear category that is abelian and
finite (finite-dimensional morphism spaces, all objects of finite length, enough
projectives, finitely many simple objects up to isomorphism), with a monoidal structure
whose tensor product is right exact and linear in each variable, and that is rigid: every
object has a right dual and a left dual.

Convention: nothing is asked of the endomorphisms of the unit object, which need not be simple.

See more: dsps-dualizable-tensor-categories p.39
See more: dsps-dualizable-tensor-categories p.38 -/
structure FinTensorCat (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  /-- The underlying linear category is abelian and finite. -/
  isFiniteAbelian : AdmitsFiniteAbelian k carrier
  /-- The tensor product is right exact and linear in each variable. -/
  tensor_bilinear : IsRightExactBilinear k (curriedTensor carrier)
  /-- Every object has a right dual and a left dual. -/
  rigid : Nonempty (RigidCategory carrier)

namespace FinTensorCat

variable {k : Type w} [Field k]

instance instCategory (C : FinTensorCat.{w, v, u} k) : Category.{v} C.carrier :=
  C.category

instance instPreadditive (C : FinTensorCat.{w, v, u} k) : Preadditive C.carrier :=
  C.preadditive

instance instLinear (C : FinTensorCat.{w, v, u} k) : Linear k C.carrier :=
  C.linear

instance instMonoidalCategory (C : FinTensorCat.{w, v, u} k) : MonoidalCategory C.carrier :=
  C.monoidal

instance instIsFiniteAbelian (C : FinTensorCat.{w, v, u} k) : AdmitsFiniteAbelian k C.carrier :=
  C.isFiniteAbelian

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

end FinBimodCat

end CatLib.TensorCategory
