/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:50 +08:00
-/
import CatLib.GroupTheory.RadicalCentralizer
import CatLib.RepresentationTheory.Projective.AffineRestriction

open CatLib Subgroup

variable {G k : Type} [Group G] [Finite G] [Field k] {ψ : G → G → kˣ}
  {A : Subgroup G} [A.Normal] (X : ProjectiveRep ψ) [Nontrivial X.V]
  {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
  (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)
  (J : Subgroup G) (size : J.index = Nat.card A)
  (stab : ∀ g, X.characterTranslation mul g = 1 → g ∈ J)
  (solv : Group.IsSolvable J)

include size stab solv cent in
example (T : Subgroup (G ⧸ centralizer (A : Set G))) (ns : ¬ Group.IsSolvable T) :
    Nontrivial (groupCohomology.H1 (ProjectiveRep.subgroupCharacterRepresentation A k T)) :=
  X.nontrivial_character_H1_subgroup mul cent J stab solv
    (X.affineAction_transitive mul cent J size stab) T ns

example {p n : ℕ} [Fact p.Prime] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (pa : IsPGroup p A) (idx : J.index = p^n)
    (le : centralizer (A : Set G) ≤ J) (core : J.normalCore ≤ centralizer (A : Set G)) :
    solvableRadical G ≤ centralizer (A : Set G) :=
  solvableRadical_le_centralizer A ne minimal pa J idx le core

#print axioms centralizerAction
#print axioms centralizerAction_mk
#print axioms eq_bot_normal_pgroup_centralizer_quotient
#print axioms normal_pgroup_of_faithful_prime_power_index
#print axioms solvableRadical_le_centralizer
#print axioms ProjectiveRep.conjugationFactor
#print axioms ProjectiveRep.conjugation_push
#print axioms ProjectiveRep.conjugationFactor_prod
#print axioms ProjectiveRep.conjugationFactor_mul
#print axioms ProjectiveRep.characterTranslation
#print axioms ProjectiveRep.characterTranslation_apply
#print axioms ProjectiveRep.characterTranslation_mul
#print axioms ProjectiveRep.characterAction
#print axioms ProjectiveRep.conjugationFactor_fixed
#print axioms ProjectiveRep.characterTranslation_centralizer
#print axioms ProjectiveRep.affineTranslation
#print axioms ProjectiveRep.affineTranslation_mk
#print axioms ProjectiveRep.affineTranslation_cocycle
#print axioms ProjectiveRep.affineTranslation_nonprincipal
#print axioms H1_ne_zero_of_nonprincipal
#print axioms ProjectiveRep.characterRepresentation
#print axioms ProjectiveRep.nontrivial_character_H1
#print axioms affineMulAction
#print axioms ProjectiveRep.affineAction
#print axioms ProjectiveRep.characterTranslation_coset_eq
#print axioms ProjectiveRep.characterTranslation_surjective
#print axioms ProjectiveRep.affineAction_transitive
#print axioms ProjectiveRep.affineTranslation_restrict
#print axioms ProjectiveRep.affineTranslation_nonprincipal_subgroup
#print axioms ProjectiveRep.subgroupCharacterRepresentation
#print axioms ProjectiveRep.nontrivial_character_H1_subgroup
