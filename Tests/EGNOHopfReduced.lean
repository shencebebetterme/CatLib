/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:23:46 +08:00
-/
import CatLib.HopfAlgebra.Reduced.Basic

open CatLib

example (k : Type*) [Field k] [CharZero k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    {x : H} (hx : IsNilpotent x) : x = 0 := by
  have := commutativeHopfAlgebra_isReduced k H
  exact isNilpotent_iff_eq_zero.mp hx

#check HopfReduction.derivation_nilpotent
#check HopfReduction.euler_order
#check HopfReduction.vanishes_near_one
#check HopfReduction.exists_not_vanishing
#check HopfReduction.exists_finiteType_subbialgebra
#check commutativeHopfAlgebra_isReduced

#print axioms conv_leibniz
#print axioms HopfReduction.derivation_nilpotent
#print axioms HopfReduction.vanishes_near_one
#print axioms HopfReduction.exists_not_vanishing
#print axioms HopfReduction.exists_finiteType_subbialgebra
#print axioms HopfReduction.exists_annihilator_at_point
#print axioms commutativeHopfAlgebra_isReduced
