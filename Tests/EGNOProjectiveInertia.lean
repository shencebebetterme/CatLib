/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:42:36 +08:00
-/
import CatLib.RepresentationTheory.Projective.PerfectInertia
import CatLib.RepresentationTheory.Projective.SimpleReduction

open CatLib

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]

example (h : IsCentralType k G) (N : Subgroup G) [N.Normal] :
    ∃ (I : Subgroup (G ⧸ N)) (d : ℕ), IsCentralType k I ∧ 0 < d ∧
      Nat.card N = I.index * d^2 := by
  obtain ⟨I, d, c, pos, eq, _⟩ := h.exists_inertia N
  exact ⟨I, d, c, pos, eq⟩

example (h : IsCentralType k G) (N : Subgroup G) [N.Normal] [Group.IsPerfect N]
    {p : ℕ} (odd : Odd ((Nat.card N).factorization p))
    (out : ¬ p ∣ (MulAut.conj (G := N)).range.index) : False :=
  out (h.dvd_outer_of_odd_valuation N odd)

example (h : IsCentralType k G)
    (hall : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G → HasHallObstruction S)
    (large : ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S → IsGroupSection S G →
      ∀ J : Subgroup S, Group.IsSolvable J → 1 < J.index →
        ∀ p a : ℕ, p.Prime → J.index ≠ p^a) :
    Group.IsSolvable G := by
  apply h.isSolvable_of_simple_sections
  intro S _ _ _ nonab sec
  refine ⟨hall S nonab sec, ?_⟩
  rintro ⟨A, _, _, J, p, a, _, pr, _, _, sol, pos, eq, _⟩
  exact large S nonab sec J sol pos p a pr eq

#print axioms ProjectiveRep.commutant
#print axioms ProjectiveRep.mem_commutant
#print axioms ProjectiveRep.commutantEquivEnd
#print axioms ProjectiveRep.commutant_rank
#print axioms ProjectiveRep.DivisionGrading.degrees
#print axioms ProjectiveRep.DivisionGrading.support
#print axioms ProjectiveRep.DivisionGrading.representatives
#print axioms ProjectiveRep.DivisionGrading.basis
#print axioms ProjectiveRep.DivisionGrading.basis_apply
#print axioms ProjectiveRep.DivisionGrading.card_support
#print axioms ProjectiveRep.DivisionGrading.centralType
#print axioms ProjectiveRep.Clifford.cut
#print axioms ProjectiveRep.Clifford.cut_cut
#print axioms ProjectiveRep.Clifford.cut_total
#print axioms ProjectiveRep.Clifford.cut_shift
#print axioms ProjectiveRep.Clifford.grade
#print axioms ProjectiveRep.Clifford.part
#print axioms ProjectiveRep.Clifford.part_apply
#print axioms ProjectiveRep.Clifford.part_mem
#print axioms ProjectiveRep.Clifford.part_total
#print axioms ProjectiveRep.Clifford.part_grade
#print axioms ProjectiveRep.Clifford.grade_mul
#print axioms ProjectiveRep.Clifford.kernelValues
#print axioms ProjectiveRep.Clifford.shift_one
#print axioms ProjectiveRep.Clifford.kernelValues_mem
#print axioms ProjectiveRep.Clifford.kernelValues_stable
#print axioms ProjectiveRep.Clifford.cut_one_eq
#print axioms ProjectiveRep.Clifford.zero_of_kernelValues_top
#print axioms ProjectiveRep.Clifford.injective_of_grade
#print axioms ProjectiveRep.Clifford.proportional_of_grade
#print axioms ProjectiveRep.Clifford.grade_one
#print axioms ProjectiveRep.Clifford.divisionGrading
#print axioms ProjectiveRep.Clifford.irreducible_of_basis
#print axioms ProjectiveRep.Clifford.exists_irreducible
#print axioms ProjectiveRep.Clifford.coinduced_rank
#print axioms ProjectiveRep.Clifford.commutes_perfect
#print axioms ProjectiveRep.Clifford.commutes_derived
#print axioms ProjectiveRep.Clifford.centralShift
#print axioms ProjectiveRep.Clifford.centralShift_ne_zero
#print axioms ProjectiveRep.Clifford.centralShift_grade
#print axioms IsCentralType.exists_inertia
#print axioms ProjectiveRep.index_dvd_outer
#print axioms IsCentralType.perfect_inertia
#print axioms IsCentralType.dvd_outer_of_odd_valuation
#print axioms IsGroupSection
#print axioms IsGroupSection.of_subgroup
#print axioms IsGroupSection.of_quotient
#print axioms IsGroupSection.refl
#print axioms IsGroupSection.card_dvd
#print axioms relIndex_dvd_index_of_normal_right
#print axioms exists_nonsolvable_simple_section
#print axioms ProjectiveRep.solvable_centralizer_of_inertia
#print axioms ProjectiveRep.simple_section_of_conjugation
#print axioms HasSolvableIndexAction
#print axioms HasSolvableIndexAction.of_dvd
#print axioms IsCentralType.solvable_inertia_alternative
#print axioms IsCentralType.pgroup_inertia_alternative
#print axioms HasHallObstruction
#print axioms IsCentralType.excludes_hall_component
#print axioms IsCentralType.exists_exceptional_simple_section
#print axioms IsCentralType.isSolvable_of_simple_sections
#print axioms exists_component_or_normal_pgroup
