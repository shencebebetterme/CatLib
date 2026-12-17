/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Classification
public import CatLib.Models.RankThree.UnitaryRealizations

/-! # Classification and unitary realization in rank three -/

@[expose] public section

noncomputable section
open CategoryTheory CatLib
namespace CatLib.RankThree

/-- Theorem 1.1. Exhaustion and uniqueness for the based Grothendieck ring,
sphericality of the given category, and unitary existence for every row. -/
theorem theorem_1_1 {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (hr : Fintype.card (SimpleClass C) = 3) :
    (∃! a, Nonempty (Categorification (table_laws a).basedRingData ℂ C)) ∧
      AdmitsSphericalStructure C ∧ (∀ a, Nonempty (UnitaryRealization a)) :=
  ⟨grothendieck_ring_classification hr, category_admits_spherical hr, fun a => ⟨unitaryRealization a⟩⟩

end CatLib.RankThree
