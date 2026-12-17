/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:17:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaTensor
public import CatLib.TensorCategory.Module.BlockMoritaDual
public import CatLib.TensorCategory.Module.BlockMoritaFaithful

/-! # Morita equivalence of diagonal blocks (EGNO 7.17.5)

The off-diagonal block is realized by the equivalent category of module
functors between columns. Under evaluation at the unit summand its objects
are the objects of the full subcategory `Block u v`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe a b
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type a} [Category.{b} C]
    [FiniteMultitensorCategory k C] {U V : C} [Simple U] [Simple V]
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

local notation "R" => RightExactModuleFunctor C (Column u) (Column v) k

/-- The comparison on the off-diagonal block, realized by right translations.
The source acts by precomposition and the target by postcomposition. -/
def blockDualEquivalence (hc : IsIndecomposableMultitensorCategory C) :
    letI := columnLinear k u
    letI := columnLinear k v
    letI := columnFinite k u
    letI := columnFinite k v
    letI := blockFiniteTensor k u
    letI := blockFiniteTensor k v
    letI := diagonalEquivalenceMonoidal k u
    letI := RightExactModuleFunctor.abelian k C (Column u) (Column v)
    letI := RestrictAction.action (diagonalEquivalence k u).functor R
    MoritaDualEquivalence (C := Block u u) (D := Block v v) k R := by
  let := columnLinear k u
  let := columnLinear k v
  let := columnFinite k u
  let := columnFinite k v
  let := blockFiniteTensor k u
  let := blockFiniteTensor k v
  let := DualModuleCategory.reverseFiniteMultitensorOfExact k (columnExact k u)
  let := DualModuleCategory.reverseFiniteMultitensorOfExact k (columnExact k v)
  let := diagonalEquivalenceLinear k u
  let := diagonalEquivalenceLinear k v
  let := diagonalEquivalenceMonoidal k u
  let := diagonalEquivalenceMonoidal k v
  let := RightExactModuleFunctor.abelian k C (Column u) (Column v)
  let d := dualEquivalence k (columnExact k u) (columnExact k v) (column_faithful k u hc)
  exact (d.ofTensorEquivalence (diagonalEquivalence k v)).restrictAlong
    (diagonalEquivalence k u).functor

/-- Any two diagonal blocks of a finite indecomposable multitensor category
over an algebraically closed field are categorically Morita equivalent. -/
theorem blockMoritaEquivalent (hc : IsIndecomposableMultitensorCategory C) :
    letI := blockFiniteTensor k u
    letI := blockFiniteTensor k v
    AreCategoricallyMoritaEquivalent.{max a b, max a b} k (Block u u) (Block v v) := by
  let := blockFiniteTensor k u
  let := blockFiniteTensor k v
  let := columnLinear k u
  let := columnLinear k v
  let := columnFinite k u
  let := columnFinite k v
  let := diagonalEquivalenceLinear k u
  let := diagonalEquivalenceLinear k v
  let := diagonalEquivalenceMonoidal k u
  let := diagonalEquivalenceMonoidal k v
  exact ofEquivalences k (columnExact k u) (columnExact k v) (column_faithful k u hc)
    (diagonalEquivalence k u) (diagonalEquivalence k v)

end CatLib.BlockMorita
