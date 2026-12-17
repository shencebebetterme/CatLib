/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Center.CenterColumns
public import CatLib.Classification.RankTwo.Center.CenterPairedMaschke
public import CatLib.FusionCategory.Center.CenterSection
public import CatLib.Classification.RankTwo.Classification

/-! # Existence of a braiding in positive rank-two fusion rules

The fusion center supplies a tensor-closed lift of the nonunit simple.
Forgetting that subcategory is a tensor equivalence with the original category.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section

namespace CatLib.RankTwo

open CatLib CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

/-- A rank-two complex fusion category with a positive nonunit coefficient
admits a braiding (Ostrik, Corollary 2.1). -/
theorem Presentation.exists_braiding_of_positive (P : Presentation ℂ C)
    (hr : Fintype.card (SimpleClass C) = 2) (hn : 0 < P.n) : Nonempty (BraidedCategory C) := by
  let := fusionCategory_center ℂ C
  obtain ⟨σ, hσ, hu, ht⟩ := P.center_section_data hr hn
  exact ⟨braidingOfCenterSection σ (fun i => (hσ i).some) hu ht⟩

/-- A rank-two category admits a spherical structure as soon as the
positive-coefficient braided case admits a pivot. -/
theorem spherical_of_pivotal_braided_case (hr : Fintype.card (SimpleClass C) = 2)
    (h : ∀ P : Presentation ℂ C, 0 < P.n → BraidedCategory C → Nonempty (PivotalStructure C)) :
    AdmitsSphericalStructure C := by
  obtain ⟨P⟩ := nonempty_presentation ℂ C hr
  by_cases hn : P.n = 0
  · obtain ⟨p, hs, _⟩ := pointed_spherical (P.pointed_of_zero hn)
    exact ⟨p, hs⟩
  · have hp := Nat.pos_of_ne_zero hn
    obtain ⟨p⟩ := h P hp (P.exists_braiding_of_positive hr hp).some
    exact ⟨p, pivotal_is_spherical ℂ hr p⟩

end CatLib.RankTwo
