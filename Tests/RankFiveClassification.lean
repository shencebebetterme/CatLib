/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:20:06 +08:00
-/
module

import CatLib.Classification.RankFive.Classification

/-! # The rank-five classification without a chosen pivotal or braided structure -/

open CatLib CategoryTheory FusionTable RankFive
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]

example (h : Nat.card (SimpleClass C) = 5) :
    ∃! m, Relabels (categoryRule ℂ C) (table m) :=
  classification_of_rank_five h

example (h : Nat.card (SimpleClass C) = 5) :
    ∃ m, ∃ e : Fin 5 ≃ SimpleClass C, categoryTable ℂ e = table m := by
  obtain ⟨m,w,_⟩ := classification_of_rank_five h
  exact ⟨m,w.exists_categoryTable⟩

example (h : Nat.card (SimpleClass C) = 5) (i j k : SimpleClass C) :
    fusionMultiplicity ℂ i.rep j.rep k.rep ≤ 4 :=
  (rank_five_sharp_bounds h).1 i j k

example (h : Nat.card (SimpleClass C) = 5) :
    fusionGlobalFPDim (C := C) ℂ ≤ 48 + 24 * Real.sqrt 3 :=
  (rank_five_sharp_bounds h).2.2.1

#print axioms CatLib.RankFive.classification_of_rank_five
#print axioms CatLib.RankFive.grothendieck_ring_iso
#print axioms CatLib.RankFive.rank_five_sharp_bounds
#print axioms CatLib.RankFive.rank_iff_supported
