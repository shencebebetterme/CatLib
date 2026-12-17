/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:47:34 +08:00
-/
import CatLib.RepresentationTheory.Projective.Pair
import CatLib.RepresentationTheory.Projective.Normalization

/-! Classification by conjugacy of cohomology classes in EGNO 7.12.24. -/

open CatLib ProjectiveRep

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

example (P Q : Pair k G) :
    P.classOf = Q.classOf ↔ ∃ (x : G) (e : P.H ≃* Q.H),
      (∀ g : P.H, (e g).val = x * g.val * x⁻¹) ∧
      cohomologyClass P.cocycle = cohomologyClass (pullbackCocycle Q.cocycle e) :=
  (Pair.classOf_eq_iff P Q).trans (conjugate_iff_cohomologyClass P.cocycle Q.cocycle)

example (P : Pair k G) : ProjectiveRep.normalize P.ψ = P.ψ :=
  normalize_of_normalized P.ψ P.normalized

#check Pair
#check Pair.Classes
#check Pair.classOf_eq_iff
#check Pair.classOf_surjective
#check normalize_cocycle
#check conjugate_normalize
#check cohomologyClass_normalize
#check conjugate_iff_cohomologyClass
#check exists_normalized_of_class
#print axioms Pair.setoid
#print axioms Pair.classOf_eq_iff
#print axioms Pair.classOf_surjective
#print axioms Pair.isCentralType
#print axioms normalize_cocycle
#print axioms normalize_of_normalized
#print axioms conjugate_normalize
#print axioms normalize_conjugate_iff
#print axioms cohomologyClass_normalize
#print axioms conjugate_iff_cohomologyClass
#print axioms exists_normalized_of_class
