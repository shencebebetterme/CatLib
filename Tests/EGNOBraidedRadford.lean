import CatLib.TensorCategory.Distinguished.BraidedRadfordComparison

open CategoryTheory MonoidalCategory CatLib

universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]

example {D : C} (hD : IsDistinguishedObject D) (X : C) : Centralizes D X :=
  Radford.distinguished_centralizes k hD X

#print axioms Radford.drinfeld_reverse_comm
#print axioms Radford.Pairing.crossing_drinfeld
#print axioms Radford.isomorphism_drinfeld
#print axioms Radford.distinguished_centralizes
