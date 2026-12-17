/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:06:13 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaDual
import CatLib.TensorCategory.Module.BlockMoritaColumn

/-! The dual comparison of 7.17.5, including the column instance. -/

open CategoryTheory MonoidalCategory MonoidalOpposite
open CatLib CatLib.DualModuleCategory CatLib.BlockMorita
open scoped CatLib.SerreSubcategory

#check dualEquivalence
#check areCategoricallyMoritaEquivalent
#check BlockMorita.ofEquivalences
#check AreCategoricallyMoritaEquivalent.ofEquivalences

universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {U V : C} (i : Retract U (𝟙_ C)) (j : Retract V (𝟙_ C))

local notation "A" => (DualModuleCategory C (Column i) k)ᴹᵒᵖ
local notation "B" => (DualModuleCategory C (Column j) k)ᴹᵒᵖ

example (hf : IsFaithfulModuleCategory C (Column i)) :
    letI := columnLinear k i
    letI := columnLinear k j
    letI := columnFinite k i
    letI := columnFinite k j
    letI := reverseFiniteMultitensorOfExact k (columnExact k i)
    letI := reverseFiniteMultitensorOfExact k (columnExact k j)
    AreCategoricallyMoritaEquivalent.{max u v, max u v} k A B := by
  let := columnLinear k i
  let := columnLinear k j
  let := columnFinite k i
  let := columnFinite k j
  exact areCategoricallyMoritaEquivalent k (columnExact k i) (columnExact k j) hf

#print axioms dualEquivalence
#print axioms areCategoricallyMoritaEquivalent
#print axioms BlockMorita.ofEquivalences
#print axioms AreCategoricallyMoritaEquivalent.ofEquivalences
