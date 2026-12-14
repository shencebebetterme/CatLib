import CatLib.Modular.WZW.TypeADimension
import CatLib.Modular.WZW.TypeCClosure
import CatLib.Modular.WZW.AlcoveVerlinde

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) (a : Weight (.A 4) k) : a.HasAlcoveCharacter := TypeA.characters _ a
example (k : ℕ) (a : Weight (.C 3) k) : a.HasAlcoveCharacter := TypeC.characters _ a

example (k : ℕ) : ModularTensorCategory ℂ (TypeC.closed (n := 4) (by decide) k).Supported :=
  TypeC.modular _ k

#print axioms DynkinType.character_reciprocity
#print axioms DynkinType.ratio_of_probeDifference
#print axioms TypeA.dimension
#print axioms TypeA.characters
#print axioms TypeC.exterior_character
#print axioms TypeC.positive_step
#print axioms TypeC.vector_difference
#print axioms TypeC.closed
#print axioms TypeC.dimension
#print axioms TypeC.characters
