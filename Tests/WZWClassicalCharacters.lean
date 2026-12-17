/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:34:49 +08:00
-/
import CatLib.Modular.WZW.TypeADimension
import CatLib.Modular.WZW.TypeBClosure
import CatLib.Modular.WZW.TypeCClosure
import CatLib.Modular.WZW.TypeDClosure
import CatLib.Modular.WZW.AlcoveVerlinde

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) (a : Weight (.A 4) k) : a.HasAlcoveCharacter := TypeA.characters _ a
example (k : ℕ) (a : Weight (.C 3) k) : a.HasAlcoveCharacter := TypeC.characters _ a

example (k : ℕ) (a : Weight (.B 2) k) : a.HasAlcoveCharacter := TypeB.characters _ a
example (k : ℕ) (a : Weight (.D 4) k) : a.HasAlcoveCharacter := TypeD.characters _ a

example (k : ℕ) : ModularTensorCategory ℂ (TypeB.closed (n := 2) (by decide) k).Supported :=
  TypeB.modular _ k

example (k : ℕ) : ModularTensorCategory ℂ (TypeC.closed (n := 4) (by decide) k).Supported :=
  TypeC.modular _ k

#print axioms DynkinType.character_reciprocity
#print axioms DynkinType.ratio_of_probeDifference
#print axioms Weight.multiplicity_of_injective_degree
#print axioms TypeB.vector_difference
#print axioms TypeB.closed
#print axioms TypeB.dimension
#print axioms TypeB.characters
#print axioms TypeD.closed
#print axioms TypeD.dimension
#print axioms TypeD.characters
#print axioms TypeA.dimension
#print axioms TypeA.characters
#print axioms TypeC.exterior_character
#print axioms TypeC.positive_step
#print axioms TypeC.vector_difference
#print axioms TypeC.closed
#print axioms TypeC.dimension
#print axioms TypeC.characters
