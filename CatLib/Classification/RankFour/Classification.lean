/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.ShortClassification
public import CatLib.Classification.RankFour.Census.PrimitiveModels
public import CatLib.Classification.RankFour.InvertibleClassification
public import CatLib.Classification.RankFour.UniformBounds

/-! # Classification of rank-four complex fusion rings

The exhaustiveness and uniqueness statements of Theorem 1.1 of
[Dong, Palcoux and Plessis](https://hexagonmath.org/pdf/2611.00645v2).
Sphericality bounds the self-dual primitive case. A small-generator bound and the third
moment leave eleven tuples. The d-number and fourth-indicator
obstructions reduce these to the four model tables.
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization Census

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The based Grothendieck ring of every rank-four complex fusion category
is represented by exactly one of the fifteen rings in Table 1. -/
theorem classification_of_spherical_bounded_rank_four [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C)=4)
    (spherical : AdmitsSphericalStructure C)
    (cut : SelfDualSimples C → fusionGlobalFPDim (C := C) ℂ < 3600) :
    ∃! m : Model, m.Represents C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_cases inv : ∃ g : SimpleClass C, g ≠ fusionUnitClass ℂ ∧ IsTensorInvertible g.rep
    · obtain ⟨g,ng,hg⟩ := inv
      exact classification_of_spherical_selfDual_invertible sd rank g spherical ng hg
    obtain ⟨p,hs⟩ := spherical
    rcases perron_or_fibonacci rank p hs with ⟨σ,hp⟩ | fib
    · obtain ⟨e,hu,mem⟩ := short_candidates_of_global sd rank (fun i hi h => inv ⟨i,hi,h⟩)
        p hs σ hp (cut sd)
      exact classification_of_short_candidate sd e hu p hs mem
    · exact Model.unique_of_represents (Fintype.equivFinOfCardEq rank).symm fib
  · obtain ⟨m,_,hm,unique⟩ := classification_of_nonselfdual rank sd
    exact ⟨m,hm,unique⟩

/-- Every rank-four complex fusion category has exactly one of the
fifteen based Grothendieck rings of Table 1. -/
theorem classification_of_rank_four (rank : Nat.card (SimpleClass C) = 4) :
    ∃! m : Model, m.Represents C := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  exact classification_of_spherical_bounded_rank_four (by rwa [Nat.card_eq_fintype_card] at rank)
    (spherical_of_rank_four rank) (fun _ => (rank_four_uniform_bounds rank).1)

/-- The integral ring isomorphism identifies the entire distinguished
basis with the classes of simple objects in the Grothendieck ring. -/
theorem grothendieck_ring_iso_table_one (rank : Nat.card (SimpleClass C) = 4) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i)=GrothendieckRing.of (e i).rep := by
  obtain ⟨m,⟨rep⟩,_⟩ := classification_of_rank_four rank
  exact ⟨m,rep.ringEquiv,rep.indices,rep.on_basis⟩

/-- Remark 1.2 for actual categories. Either sharp bound is attained
precisely on the near-group row with parameter six. -/
theorem rank_four_sharp_bounds (rank : Nat.card (SimpleClass C) = 4) :
    (∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 6) ∧
    ((∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 6) ↔
        Model.nearGroupC3Six.Represents C) ∧
    fusionGlobalFPDim (C:=C) ℂ ≤ 24+12*Real.sqrt 3 ∧
    (fusionGlobalFPDim (C:=C) ℂ = 24+12*Real.sqrt 3 ↔ Model.nearGroupC3Six.Represents C) := by
  obtain ⟨m,rep,unique⟩ := classification_of_rank_four rank
  have isRow : m = .nearGroupC3Six ↔ Model.nearGroupC3Six.Represents C :=
    ⟨fun h => h ▸ rep,fun h => (unique _ h).symm⟩
  refine ⟨fun X Y Z => (rep.multiplicity_le X Y Z).trans m.multiplicity_bound.1,?_,
    rep.globalFPDim_eq.trans_le m.spectral_dimension_bound.1,?_⟩
  · constructor
    · rintro ⟨X,Y,Z,h⟩
      have le := rep.multiplicity_le X Y Z
      rw [h] at le
      exact isRow.mp (m.multiplicity_bound.2.mp (le_antisymm m.multiplicity_bound.1 le))
    · intro h
      obtain ⟨e,he⟩ := h.numbering
      refine ⟨e 1,e 1,e 1,?_⟩
      exact congrFun (congrFun (congrFun he 1) 1) 1
  · rw [rep.globalFPDim_eq]
    exact m.spectral_dimension_bound.2.trans isRow

/-- Zero-based row numbers in Table 1 of version 2. In the printed table
the rows are sorted by multiplicity and then Frobenius–Perron dimension. -/
def tableOneIndex : Fin 15 ≃ Model where
  toFun := ![.kleinFour,.cyclicFour,.tambaraYamagamiC3,.fibonacciTimesC2,.repD10,
    .fibonacciSquared,.adjointSU2Level6,.evenPartSPrime,.adjointSU2Level7,.repA4,
    .haagerupH1,.evenPart2D2,.nearGroupC3Three,.adjointE8,.nearGroupC3Six]
  invFun
    | .kleinFour => 0 | .cyclicFour => 1 | .tambaraYamagamiC3 => 2 | .fibonacciTimesC2 => 3
    | .repD10 => 4 | .fibonacciSquared => 5 | .adjointSU2Level6 => 6 | .evenPartSPrime => 7
    | .adjointSU2Level7 => 8 | .repA4 => 9 | .haagerupH1 => 10 | .evenPart2D2 => 11
    | .nearGroupC3Three => 12 | .adjointE8 => 13 | .nearGroupC3Six => 14
  left_inv i := by fin_cases i <;> rfl
  right_inv m := by cases m <;> rfl

/-- Every rank-four fusion category has a unique row in the printed table. -/
theorem unique_table_one_row (rank : Nat.card (SimpleClass C) = 4) :
    ∃! i : Fin 15, (tableOneIndex i).Represents C := by
  obtain ⟨m,rep,unique⟩ := classification_of_rank_four rank
  refine ⟨tableOneIndex.symm m,by simpa using rep,fun i hi => ?_⟩
  exact tableOneIndex.injective ((unique _ hi).trans (tableOneIndex.apply_symm_apply m).symm)

end CatLib.RankFour
