/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:37 +08:00
-/
import CatLib.Modular.WZW.TypeDClosure
import CatLib.Modular.WZW.AlcoveVerlinde

open CatLib CatLib.WZW CategoryTheory

noncomputable section
example (n k : ℕ) (hn : 4 ≤ n) : ModularTensorCategory ℂ (TypeD.closed hn k).Supported :=
  TypeD.modular hn k

example (a : Weight (.D 4) 1) : a.HasAlcoveCharacter := TypeD.characters _ a
example (a : Weight (.D 6) 3) : a.HasAlcoveCharacter := TypeD.characters _ a

#print axioms DynkinType.probeSpace_separates
#print axioms DynkinType.difference_eq_zero_of_two
#print axioms TypeD.firstWall
#print axioms TypeD.column_character
#print axioms TypeD.vector_difference
#print axioms TypeD.closed
#print axioms TypeD.modular
#print axioms TypeD.dimension
#print axioms TypeD.characters
