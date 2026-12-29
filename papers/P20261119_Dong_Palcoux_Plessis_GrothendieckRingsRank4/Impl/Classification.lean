/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Classification

/-! # The Table 1 classification in a chosen finite enumeration

The proofs in CatLib use the intrinsic rank. These statements also
accept the finite enumeration in the notation of the paper.
-/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour

export CatLib.RankFour (classification_of_spherical_bounded_rank_four)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every rank-four fusion category realizes exactly one Table 1 ring. -/
theorem classification_of_rank_four (rank : Fintype.card (SimpleClass C)=4) :
    ∃! m : Model, m.Represents C := by
  exact CatLib.RankFour.classification_of_rank_four (by rwa [Nat.card_eq_fintype_card])

/-- The integral ring isomorphism identifies the entire distinguished
basis with the classes of simple objects in the Grothendieck ring. -/
theorem grothendieck_ring_iso_table_one (rank : Fintype.card (SimpleClass C)=4) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i)=GrothendieckRing.of (e i).rep := by
  exact CatLib.RankFour.grothendieck_ring_iso_table_one (by rwa [Nat.card_eq_fintype_card])

/-- Remark 1.2 for actual categories. Either sharp bound is attained
precisely on the near-group row with parameter six. -/
theorem rank_four_sharp_bounds (rank : Fintype.card (SimpleClass C)=4) :
    (∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 6) ∧
    ((∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 6) ↔
        Model.nearGroupC3Six.Represents C) ∧
    fusionGlobalFPDim (C:=C) ℂ ≤ 24+12*Real.sqrt 3 ∧
    (fusionGlobalFPDim (C:=C) ℂ = 24+12*Real.sqrt 3 ↔ Model.nearGroupC3Six.Represents C) := by
  exact CatLib.RankFour.rank_four_sharp_bounds (by rwa [Nat.card_eq_fintype_card])

end Papers.Rank4
