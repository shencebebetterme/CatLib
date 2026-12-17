/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:44:29 +08:00
-/
import CatLib.RepresentationTheory.Projective.ConjugateEquivalence

/-! EGNO 7.12.24. Conjugation and a coboundary do not change the module category. -/

open CatLib CategoryTheory
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {H K : Subgroup G} {ψ : H → H → kˣ} {χ : K → K → kˣ}

example (hc : ProjectiveRep.Conjugate ψ χ)
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) (h1 : ψ 1 1 = 1)
    (hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ) (h2 : χ 1 1 = 1) :
    ∃ E : ModuleEquivalence (FDRep k G) (ProjectiveRep χ) (ProjectiveRep ψ),
      E.toFunctor.Linear k :=
  hc.equivalence hψ h1 hχ h2

#check ProjectiveRep.Conjugate
#check ProjectiveRep.Conjugate.rescale
#check ProjectiveRep.Conjugate.lineator_apply_tmul
#check ProjectiveRep.Conjugate.equivalence
#print axioms ProjectiveRep.Conjugate.refl
#print axioms ProjectiveRep.Conjugate.symm
#print axioms ProjectiveRep.Conjugate.trans
#print axioms ProjectiveRep.Conjugate.rescaleEquivalence
#print axioms ProjectiveRep.Conjugate.lineator_apply_tmul
#print axioms ProjectiveRep.Conjugate.moduleEquivalence
#print axioms ProjectiveRep.Conjugate.equivalence_of_normalized
#print axioms ProjectiveRep.Conjugate.equivalence
