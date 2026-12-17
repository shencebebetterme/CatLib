/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:17:38 +08:00
-/
import CatLib.TensorCategory.Module.BlockMorita
open CategoryTheory MonoidalCategory CatLib CatLib.BlockMorita

#check columnExact
#check columnFinite
#check projectAdjunction
#check evaluationFullyFaithful
#check blockEquivalence
#check blockEquivalence_inverse_obj
#check blockEquivalence_inverse_map
#check translationComposition
#check diagonalEquivalence
#check diagonalEquivalenceLinear
#check diagonalEquivalenceMonoidal
#check blockFiniteTensor
#check blockDualEquivalence
#check blockMoritaEquivalent

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FiniteMultitensorCategory k C] {U : C} [Simple U] (u : Retract U (𝟙_ C))

example :
    letI := blockFiniteTensor k u
    (𝟙_ (Block u u)).obj = U := rfl
example (X Y : Block u u) :
    letI := blockFiniteTensor k u
    (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

#print axioms columnFinite
#print axioms projectAdjunction
#print axioms blockEquivalence
#print axioms diagonalEquivalenceMonoidal
#print axioms blockFiniteTensor
#print axioms blockDualEquivalence
#print axioms blockMoritaEquivalent
