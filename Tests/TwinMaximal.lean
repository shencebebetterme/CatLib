/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:13:03 +08:00
-/
import CatLib.GroupTheory.TwinMaximal

open CatLib

variable {G U : Type*} [Group G] [CommGroup U] {ω : G → G → G → U}
    (P : TwistedEtaleDatum ω)

-- The restriction keeps the multiplication on F and the original action of K.
example (K : Subgroup G) (le : P.F ≤ K) (sub : K ≤ P.H) (x : K) (a b : P.F) :
    (P.restrictStabilizer K le sub).γ a b = P.γ a b ∧
      (P.restrictStabilizer K le sub).R x a = P.R (Subgroup.inclusion sub x) a :=
  ⟨rfl, rfl⟩

example (n : IsNormalizedAssociator ω) (K : Subgroup G) (le : P.F ≤ K) (sub : K ≤ P.H) :
    P.BlockEmbedding (P.restrictStabilizer K le sub) 1 1 (fun _ => 1) :=
  P.restrictStabilizer_embedding n K le sub

-- The statement does not require the ambient group or its subgroups to be finite.
example (no : ∀ K : Subgroup G, P.F ≤ K → K ≤ P.H → K = P.F ∨ K = P.H) :
    IsCyclic (P.H ⧸ P.F.subgroupOf P.H) :=
  P.quotient_isCyclic_of_no_intermediate no

#print axioms quotient_subgroup_eq_bot_or_top
#print axioms TwistedEtaleDatum.quotient_isCyclic_of_no_intermediate
#print axioms TwistedEtaleDatum.restrictStabilizer
#print axioms TwistedEtaleDatum.restrictStabilizer_embedding
