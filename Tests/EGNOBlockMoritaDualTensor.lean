/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:08:11 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaDual
import CatLib.TensorCategory.Module.BlockMoritaDualTensor

/-! Diagonal tensor structures and the Morita comparison use the same tensor order. -/

open CategoryTheory MonoidalCategory MonoidalOpposite
open CatLib CatLib.DualModuleCategory CatLib.BlockMorita
open scoped CatLib.SerreSubcategory

#check FiniteTensorCategory.reverseTensor
#check reverseFiniteTensorOfIndecomposable
#check columnUnit_simple
#check diagonalTensor

universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [FiniteMultitensorCategory k C] {U V : C} [Simple U] [Simple V]
    (i : Retract U (𝟙_ C)) (j : Retract V (𝟙_ C))

local notation "A" => (DualModuleCategory C (Column i) k)ᴹᵒᵖ
local notation "B" => (DualModuleCategory C (Column j) k)ᴹᵒᵖ

example (hf : IsFaithfulModuleCategory C (Column i)) :
    letI := diagonalTensor k i
    letI := diagonalTensor k j
    AreCategoricallyMoritaEquivalent.{max u v, max u v} k A B := by
  let := columnLinear k i
  let := columnLinear k j
  let := columnFinite k i
  let := columnFinite k j
  exact areCategoricallyMoritaEquivalent k (columnExact k i) (columnExact k j) hf

#print axioms FiniteTensorCategory.reverseTensor
#print axioms reverseFiniteTensorOfIndecomposable
#print axioms columnUnit_simple
#print axioms diagonalTensor
