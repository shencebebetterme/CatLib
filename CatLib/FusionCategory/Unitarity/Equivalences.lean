/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:57:32 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Normalization
public import CatLib.FusionCategory.Unitarity.Reutter
public import CatLib.TensorCategory.Unitary.TensorCriterion

/-! # Unitary models for monoidal equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

/-- Reutter, Theorem 1. The isomorphism intertwines both monoidal structures. -/
theorem equivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_m : G.Monoidal) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,m,i,e,a,l,c,u,_⟩ := replace_equivalence F
  exact ⟨G,m,i,e,a,l,c,u⟩

/-- Reutter, Theorem 5. Transport along the comparison also preserves braiding. -/
theorem braided_equivalence [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_m : G.Braided) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧
      G.Linear ℂ ∧ i.hom.IsMonoidal ∧ IsUnitary G := by
  obtain ⟨G,m,i,e,a,l,c,u,_⟩ := replace_braided F
  exact ⟨G,m,i,e,a,l,c,u⟩

end CatLib.Unitary
