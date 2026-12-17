/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NonSelfDualClassification
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.InvertibleClassification
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusEntry
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusResult
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PrimitiveSurvivors
public import CatLib.Models.RankFour.Dimensions

/-! # Classification of rank-four complex fusion rings

The exhaustiveness and uniqueness statements of Theorem 1.1 of
[Dong, Palcoux and Plessis](https://hexagonmath.org/pdf/2611.00645v2).
Sphericality bounds the self-dual primitive case. The finite pivotal census
and categorical exclusions then identify the based ring.
-/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The based Grothendieck ring of every rank-four complex fusion category
is represented by exactly one of the fifteen rings in Table 1. -/
theorem classification_of_spherical_bounded_rank_four (rank : Fintype.card (SimpleClass C)=4)
    (spherical : AdmitsSphericalStructure C)
    (cut : SelfDualSimples C → fusionGlobalFPDim (C := C) ℂ < 3600) :
    ∃! m : Model, m.Represents C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_cases inv : ∃ g : SimpleClass C, g≠fusionUnitClass ℂ ∧ IsTensorInvertible g.rep
    · obtain ⟨g,ng,hg⟩ := inv
      exact classification_of_spherical_selfDual_invertible sd rank g spherical ng hg
    · obtain ⟨p,hs⟩ := spherical
      obtain ⟨e,hu,hb,mem,sieve⟩ := pivotal_census_entry_of_bound sd rank (cut sd) (fun i hi h => inv ⟨i,hi,h⟩)
      exact classification_of_primitive_candidate sd e hu p hs (mem_pivotalCandidates hb mem sieve)
  · obtain ⟨m,_,hm,unique⟩ := classification_of_nonselfdual rank sd
    exact ⟨m,hm,unique⟩

/-- Every rank-four fusion category realizes exactly one Table 1 ring. -/
theorem classification_of_rank_four (rank : Fintype.card (SimpleClass C)=4) :
    ∃! m : Model, m.Represents C := by
  have spherical := spherical_of_rank_four rank
  apply classification_of_spherical_bounded_rank_four rank spherical
  obtain ⟨p, hs⟩ := spherical
  exact fun sd => selfDual_globalFPDim_lt_3600 sd rank p hs

/-- The integral ring isomorphism identifies the entire distinguished
basis with the classes of simple objects in the Grothendieck ring. -/
theorem grothendieck_ring_iso_table_one (rank : Fintype.card (SimpleClass C)=4) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i)=GrothendieckRing.of (e i).rep := by
  obtain ⟨m,⟨rep⟩,_⟩ := classification_of_rank_four rank
  exact ⟨m,rep.ringEquiv,rep.indices,rep.on_basis⟩

/-- Remark 1.2 for actual categories. Either sharp bound is attained
precisely on the near-group row with parameter six. -/
theorem rank_four_sharp_bounds (rank : Fintype.card (SimpleClass C)=4) :
    (∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 6) ∧
    ((∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 6) ↔
        Model.nearGroupC3Six.Represents C) ∧
    fusionGlobalFPDim (C:=C) ℂ ≤ 24+12*Real.sqrt 3 ∧
    (fusionGlobalFPDim (C:=C) ℂ = 24+12*Real.sqrt 3 ↔ Model.nearGroupC3Six.Represents C) := by
  obtain ⟨m,rep,unique⟩ := classification_of_rank_four rank
  let f := (Fintype.equivFinOfCardEq rank).symm
  obtain ⟨π,he⟩ := (m.represents_iff f).mp rep
  let e := π.trans f
  have ht : categoryTable ℂ e=m.table := funext fun i => funext fun j => funext fun k => (he i j k).symm
  have changeBasis (x y z) : fusionMultiplicity ℂ (e x).rep (e y).rep (e z).rep=m.table x y z :=
    congrFun (congrFun (congrFun ht x) y) z
  have isRow : m=.nearGroupC3Six ↔ Model.nearGroupC3Six.Represents C :=
    ⟨fun h => h ▸ rep,fun h => (unique _ h).symm⟩
  have le (i j k) : m.table i j k ≤ m.table.multiplicity :=
    (Finset.le_sup (f:=m.table i j) (Finset.mem_univ k)).trans
      ((Finset.le_sup (f:=fun j => Finset.univ.sup (m.table i j)) (Finset.mem_univ j)).trans
        (Finset.le_sup (f:=fun i => Finset.univ.sup fun j => Finset.univ.sup (m.table i j)) (Finset.mem_univ i)))
  have peak : (∃ i j k, m.table i j k=6) ↔ m=.nearGroupC3Six := by
    constructor
    · rintro ⟨i,j,k,h⟩
      exact m.multiplicity_bound.2.mp (le_antisymm m.multiplicity_bound.1 (h ▸ le i j k))
    · rintro rfl; exact ⟨1,1,1,rfl⟩
  have dim := categoryTable_globalFPDim ℂ e
  rw [ht] at dim
  refine ⟨?_,?_,dim ▸ m.spectral_dimension_bound.1,dim ▸ m.spectral_dimension_bound.2.trans isRow⟩
  · intro X Y Z
    obtain ⟨i,rfl⟩ := e.surjective X
    obtain ⟨j,rfl⟩ := e.surjective Y
    obtain ⟨k,rfl⟩ := e.surjective Z
    exact (changeBasis i j k).trans_le ((le i j k).trans m.multiplicity_bound.1)
  · rw [←isRow,←peak]
    constructor
    · rintro ⟨X,Y,Z,h⟩
      obtain ⟨i,rfl⟩ := e.surjective X
      obtain ⟨j,rfl⟩ := e.surjective Y
      obtain ⟨k,rfl⟩ := e.surjective Z
      exact ⟨i,j,k,(changeBasis i j k).symm.trans h⟩
    · rintro ⟨i,j,k,h⟩
      exact ⟨e i,e j,e k,(changeBasis i j k).trans h⟩

end Papers.Rank4
