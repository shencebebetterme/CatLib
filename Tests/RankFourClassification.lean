/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:43 +08:00
-/
module

public import CatLib.Classification.RankFour.Classification
public import CatLib.Classification.RankFour.ModelDimension
public import CatLib.Models.RankFour.DimensionOrbits

/-! # The fifteen based rings, from the intrinsic rank alone -/

open CategoryTheory CatLib CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (rank : Nat.card (SimpleClass C) = 4) : ∃! m : Model, m.Represents C :=
  classification_of_rank_four rank

example (rank : Nat.card (SimpleClass C) = 4) :
    ∃ (m : Model) (φ : m.table_laws.regularAlgebra ≃+* GrothendieckRing C)
      (e : Fin 4 ≃ SimpleClass C),
      ∀ i, φ (m.table_laws.basis i) = GrothendieckRing.of (e i).rep :=
  grothendieck_ring_iso_table_one rank

example (rank : Nat.card (SimpleClass C) = 4) :
    (∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 6) ↔
      fusionGlobalFPDim (C := C) ℂ = 24 + 12 * Real.sqrt 3 := by
  obtain ⟨_,mul,_,dim⟩ := rank_four_sharp_bounds rank
  exact mul.trans dim.symm

example {m : Model} (rep : m.Represents C) :
    ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = m.table :=
  rep.numbering

example : Census.shortCandidates.length = 11 := by decide +kernel
example : Census.forbidden.length = 10 := by decide +kernel
example : tableOneIndex 14 = .nearGroupC3Six := rfl

#print axioms Census.short_candidates_of_global
#print axioms Census.avoids_forbidden
#print axioms Census.fixed_interior_outputs
#print axioms classification_of_rank_four
#print axioms grothendieck_ring_iso_table_one
#print axioms unique_table_one_row
#print axioms rank_four_sharp_bounds
#print axioms ModelDimension.dichotomy
