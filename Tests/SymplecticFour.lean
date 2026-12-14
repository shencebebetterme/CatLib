import CatLib.Models.WZW.SymplecticFour.Local
import CatLib.Models.Ising.Witt

open CategoryTheory CatLib WZW.SymplecticFour

example : AdmitsSphericalStructure E.C :=
  ⟨ribbon.toBraidingTwist.toPivotal, ribbon.isSpherical⟩

example (p q : PivotalStructure E.C) : p = q := E_unique.elim p q

#print axioms J_square
#print axioms J_self
#print axioms regular_etale
#print axioms witt_E
#print axioms E_invertible
#print axioms E_positive
#print axioms E_unique
#print axioms Ising.model21Data
#print axioms Ising.model7Data
