/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:22 +08:00
-/
module

import CatLib.RepresentationTheory.Projective.MinimalScalar
import CatLib.RepresentationTheory.Projective.CharacterShift

open CatLib.ProjectiveRep

#check minimal_pairing
#check symmetric_centralizer

#print axioms symmetric_conjugate
#print axioms pairing_with_minimal
#print axioms minimal_pairing
#print axioms card_le_index_of_characters
#print axioms symmetric_centralizer

#check Clifford.minimal_scalar
#print axioms Clifford.card_le_degree_sq_of_separates
#print axioms Clifford.minimal_scalar
#check Clifford.characterShift_mem
#print axioms Clifford.characterShift_mem
