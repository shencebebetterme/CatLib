/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:48:55 +08:00
-/
module

import CatLib.RepresentationTheory.Projective.CyclicSylowSection

open CatLib

#check SatisfiesMp
#check IsCentralType.excludes_sylow_section
#check IsCentralType.excludes_cyclic_sylow_section
#check IsCentralType.excludes_cyclic_sylow_component

#print axioms CyclicSylow.eq_one_of_coprime
#print axioms CyclicSylow.exists_abelian_lift
#print axioms CyclicSylow.eq_one_of_mem_derived_center
#print axioms CyclicSylow.exists_derived_lift
#print axioms SatisfiesMp.of_cyclic
#print axioms SatisfiesMp.fixed_of_discrepancy
#print axioms IsCentralType.excludes_sylow_section
#print axioms ProjectiveRep.exists_noncommuting_extension_lift
#print axioms IsCentralType.excludes_cyclic_sylow_section
#print axioms IsCentralType.excludes_cyclic_sylow_component
