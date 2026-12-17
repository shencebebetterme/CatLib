/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:08:51 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.MarkedGrading

/-! # Data of a spherical product with a marked central involution -/

@[expose] public section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory FusionCenter

/-- A spherical category with a negative central involution, its rank, and
the universal grading isomorphism recording the involution's degree. -/
structure MarkedProduct (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (Γ : Type) [Group Γ] (c : Γ) where
  T : Type 1
  [cat : Category.{0} T]
  [fusion : FusionCategory ℂ T]
  p : PivotalStructure T
  spherical : p.IsSpherical
  b : Center T
  square : b ⊗ b ≅ 𝟙_ (Center T)
  self : (β_ b b).hom = 𝟙 _
  dim : pivotalDimension ℂ p b.1 = -1
  label : SimpleClass T
  repIso : label.rep ≅ b.1
  card : Nat.card (SimpleClass T) = 2 * Nat.card Γ * Nat.card (SimpleClass C)
  e : semisimpleUniversalGradingGroup ℂ T ≃* (markedGroup C × Γ)
  mark : e ((semisimpleUniversalGrading ℂ T).degree label) = (signDegree C, c)

attribute [instance] MarkedProduct.cat MarkedProduct.fusion

end CatLib.BalancedCover
