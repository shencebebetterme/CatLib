/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:07:02 +08:00
-/
import CatLib.RepresentationTheory.Projective.Centralizer

open CatLib Module

universe u v

-- At a counterexample to EGNO 7.12.23 we obtain an ordinary counterexample
-- with cyclic center, in the convention of Howlett and Isaacs.
example {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (h : IsCentralType k G) (hn : ¬ Group.IsSolvable G) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E), ¬ Group.IsSolvable E ∧
      IsCyclic (Subgroup.center E) ∧ Nonempty (E ⧸ Subgroup.center E ≃* G) ∧
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
        (ρ : Representation k E V), Function.Injective ρ ∧ ρ.IsIrreducible ∧
        (Subgroup.center E).index = (finrank k V) ^ 2 := by
  obtain ⟨E, _, _, π, hπ, hc, hz, hρ⟩ := h.exists_cyclic_central_extension
  refine ⟨E, inferInstance, inferInstance, fun hs ↦ hn (Group.isSolvable_of_surjective hπ),
    hz, ?_, hρ⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hc.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩

#print axioms ProjectiveRep.specialLinearExtension
#print axioms ProjectiveRep.extensionProjection_surjective
#print axioms ProjectiveRep.scalarLift_surjective
#print axioms ProjectiveRep.finite_specialLinearExtension
#print axioms ProjectiveRep.cyclic_extensionProjection_ker
#print axioms ProjectiveRep.extensionProjection_ker_eq_center
#print axioms ProjectiveRep.extensionRepresentation_injective
#print axioms ProjectiveRep.span_range_extensionRepresentation
#print axioms ProjectiveRep.extensionRepresentation_irreducible
#print axioms IsCentralType.exists_projective_basis
#print axioms IsCentralType.exists_cyclic_central_extension
#print axioms exists_smul_trace_of_cyclic
#print axioms ProjectiveRep.coord_one_mul_comm
#print axioms ProjectiveRep.trace_eq_finrank_mul_coord_one
#print axioms ProjectiveRep.finrank_ne_zero_in_field
#print axioms ProjectiveRep.character_extensionRepresentation_ne_zero_iff
#print axioms IsCentralType.card_ne_zero_in_field
#print axioms ProjectiveRep.commute_lifts_pow
#print axioms ProjectiveRep.exists_noncommuting_lift
#print axioms IsCentralType.not_isCyclic_centralizer
#print axioms IsCentralType.isSolvable_of_cyclic_centralizers
