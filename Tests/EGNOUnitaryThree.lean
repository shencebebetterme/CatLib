/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:32:04 +08:00
-/
import CatLib.GroupTheory.UnitaryThreeDegree

open CatLib Matrix Subgroup

example {F : Type*} [Field F] [Finite F] [StarRing F] (card : Nat.card F = 9)
    (star_pow : ∀ x : F, star x = x^3)
    (N : Subgroup (specialUnitaryGroup (Fin 3) F)) [N.Normal]
    (cent : N ≤ center (specialUnitaryGroup (Fin 3) F))
    (J : Subgroup (specialUnitaryGroup (Fin 3) F ⧸ N)) (sol : Group.IsSolvable J)
    (cop : Nat.Coprime 3 J.index) : 27 ≤ J.index :=
  CatLib.Unitary.three_degree_cube (Q := 3) le_rfl card star_pow N cent J sol cop

#check CatLib.Unitary.three_degree
#check CatLib.Unitary.three_degree_cube

open CatLib.Unitary.Three

#print axioms upper_mul
#print axioms upper_inv
#print axioms lower_mul
#print axioms lower_inv
#print axioms swap_upper
#print axioms scale_norm
#print axioms CatLib.Unitary.Three.flip
#print axioms opposite
#print axioms derived
#print axioms excludes_lower
#print axioms unipotent_le
#print axioms exists_embedding
#print axioms unipotent_card
#print axioms index_of_upper
#print axioms degree
#print axioms CatLib.Unitary.three_degree_cube
#print axioms CatLib.Unitary.three_degree
