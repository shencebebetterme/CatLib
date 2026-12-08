module

public import CatLib.TensorCategory.Basic

public import papers.Rank4.NonSelfDualClassification
public import papers.Rank4.InvertibleClassification
public import papers.Rank4.PivotalCensusEntry
public import papers.Rank4.PivotalCensusResult
public import papers.Rank4.PrimitiveSurvivors

/-! # Classification of rank-four complex fusion rings

Theorem 1.1 of [Palcoux](https://hexagonmath.org/2611.00645v1). Sphericality
puts the self-dual primitive case within the finite pivotal census of
[Dong–Palcoux–Plessis](https://arxiv.org/abs/2609.33272v2). Central induction
and the twist identities exclude all its candidates outside Table 1.
-/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The based Grothendieck ring of every rank-four complex fusion category
is represented by exactly one of the fifteen rings in Table 1. -/
theorem classification_of_rank_four (rank : Fintype.card (SimpleClass C)=4) :
    ∃! m : Model, m.Represents C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_cases inv : ∃ g : SimpleClass C, g≠fusionUnitClass ℂ ∧ IsTensorInvertible g.rep
    · obtain ⟨g,ng,hg⟩ := inv
      exact classification_of_selfDual_invertible sd rank g ng hg
    · obtain ⟨p,hs⟩ := spherical_of_rank_four rank
      obtain ⟨e,hu,hb,mem,sieve⟩ := pivotal_census_entry_of_rank sd rank (fun i hi h => inv ⟨i,hi,h⟩)
      exact classification_of_primitive_candidate sd e hu p hs (mem_pivotalCandidates hb mem sieve)
  · obtain ⟨m,_,hm,unique⟩ := classification_of_nonselfdual rank sd
    exact ⟨m,hm,unique⟩

/-- The integral ring isomorphism identifies the entire distinguished
basis with the classes of simple objects in the Grothendieck ring. -/
theorem grothendieck_ring_iso_table_one (rank : Fintype.card (SimpleClass C)=4) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i)=GrothendieckRing.of (e i).rep := by
  obtain ⟨m,⟨rep⟩,_⟩ := classification_of_rank_four rank
  exact ⟨m,rep.ringEquiv,rep.indices,rep.on_basis⟩

end Papers.Rank4
