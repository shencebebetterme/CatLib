/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:53:52 +08:00
-/
import CatLib.RepresentationTheory.Projective.HowlettIsaacs

open CatLib

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

example (m : IsCentralType.MinimalCounterexample k G)
    [Group.IsNilpotent (solvableRadical G)] {p : ℕ} [Fact p.Prime]
    (d : p ∣ Nat.card (solvableRadical G)) {S : Type*} [Group S] {H : Subgroup G}
    (hn : H.IsSubnormal) (f : H →* S) (sur : Function.Surjective f) :
    ¬ SatisfiesCp S p := m.not_satisfiesCp _ d hn f sur

example (h : IsCentralType k G) (supp : HasRadicalSupplements.{u, v} k)
    (choice : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p S),
        IsCyclic P ∧ p ∣ Nat.card S ∧ SatisfiesCp S p) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_howlett_isaacs supp
  intro S _ _ _ nonab
  obtain ⟨p, _, P, _, dvd, cp⟩ := choice S nonab
  exact HasHowlettIsaacsPrime.of_cyclic P dvd cp

#print axioms SatisfiesCp
#print axioms relIndex_dvd_index_of_subnormal
#print axioms solvable_index_of_subnormal_quotient
#print axioms not_satisfiesCp_of_subnormal_quotient
#print axioms solvable_comap
#print axioms solvable_sup
#print axioms solvableRadical
#print axioms le_solvableRadical
#print axioms solvableRadical_isGreatest
#print axioms solvableRadical_normal
#print axioms solvableRadical_solvable
#print axioms eq_bot_of_solvable_normal_quotient_radical
#print axioms card_ker_subgroupComap
#print axioms conjugates_comap
#print axioms exists_radical_section
#print axioms IsCentralType.exists_minimal_counterexample
#print axioms IsCentralType.MinimalCounterexample.solvable_inertia
#print axioms IsCentralType.MinimalCounterexample.not_satisfiesCp_of_normal_pgroup
#print axioms IsCentralType.MinimalCounterexample.not_satisfiesCp
#print axioms characteristic_ker_of_pgroup
#print axioms exists_central_quotient
#print axioms SatisfiesCentralMp
#print axioms SatisfiesMp.central
#print axioms SatisfiesCentralMp.satisfiesMp
#print axioms satisfiesMp_iff_central
#print axioms HasHowlettIsaacsPrime
#print axioms HasRadicalSupplements
#print axioms HasHowlettIsaacsPrime.of_cyclic
#print axioms IsCentralType.MinimalCounterexample.nilpotent_radical
#print axioms IsCentralType.MinimalCounterexample.exceptional_component
#print axioms IsCentralType.isSolvable_of_howlett_isaacs
#print axioms IsCentralType.MinimalCounterexample.smaller
#print axioms IsCentralType.excludes_sylow_section
