import papers.PivotalAndSpherical.Symplectic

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
#print axioms S_charge
#print axioms S_signature
#print axioms LinWangZheng.exists_gamma
#print axioms LinWangZheng.theorem_2_1_charge
#print axioms LinWangZheng.theorem_2_1_no_pivot
#print axioms Ising.model21_class
#print axioms Witt.fermionicFour_of_primitive
#print axioms class_eq_ising_of_etale
#print axioms LinWangZheng.theorem_2_1_of_adjoint_algebra
#print axioms LinWangZheng.corollary_3_2_of_adjoint_algebra
