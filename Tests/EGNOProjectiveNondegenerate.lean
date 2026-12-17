/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:40:19 +08:00
-/
import CatLib.RepresentationTheory.Projective.Nondegenerate

/-! EGNO 7.12.21, the square order observation, and the algebraic part of 7.12.24. -/

open CategoryTheory CatLib
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G] {L : Subgroup G} [Finite L]
    {ψ : L → L → kˣ}
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

example (e : ProjectiveRep ψ ≌ FGModuleCat.{u} k) : ProjectiveRep.Nondegenerate hψ h1 :=
  ProjectiveRep.nondegenerate_of_equivalence hψ h1 e

example [IsAlgClosed k] (h : ProjectiveRep.Nondegenerate hψ h1) :
    IsSquare (Nat.card L) ∧ ∃ e : ProjectiveRep ψ ≌ FGModuleCat.{u} k, e.functor.Linear k :=
  ⟨h.card_isSquare, (ProjectiveRep.nondegenerate_iff hψ h1).mp h⟩

#check FiniteModuleRep.isSimpleRing_iff_linearEquivalence
#check FiniteModuleRep.isSimpleRing_of_equivalence
#check ProjectiveRep.Nondegenerate
#check ProjectiveRep.finrank_twistedGroupAlgebra
#check ProjectiveRep.nondegenerate_iff
#check IsCentralType
#check isCentralType_iff
#check IsCentralType.card_isSquare
#print axioms FiniteModuleRep.exists_linearEquivalence_of_isSimpleRing
#print axioms FiniteModuleRep.isSimpleRing_of_equivalence
#print axioms FiniteModuleRep.isSimpleRing_iff_linearEquivalence
#print axioms ProjectiveRep.finrank_twistedGroupAlgebra
#print axioms ProjectiveRep.nondegenerate_of_equivalence
#print axioms ProjectiveRep.nondegenerate_iff
#print axioms isCentralType_iff
#print axioms IsCentralType.card_isSquare
#print axioms ProjectiveRep.Nondegenerate.card_isSquare
