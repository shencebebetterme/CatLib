/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:41:48 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.ComparisonUnit
public import CatLib.Classification.RankFour.AdjointE8.ComparisonA
public import CatLib.Classification.RankFour.AdjointE8.ComparisonY
public import CatLib.Classification.RankFour.AdjointE8.ComparisonYLeft
public import CatLib.Classification.RankFour.AdjointE8.ComparisonYRight
public import CatLib.Classification.RankFour.AdjointE8.ComparisonAY
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The scalar equations from the pentagon on four trivalent letters -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

namespace Diagram
variable {A Y : C ⥤ C} {J : Diagram A Y}

namespace Recouples
variable {M : Coefficients} [Y.Additive] [Y.Linear ℂ] (H : J.Recouples M)

set_option maxHeartbeats 2600000


attribute [local simp] cup_fork fork_cup unit_single unit_mixed single_unit
  single_mixed mixed_unit mixed_single

private def coeff {X Z : C ⥤ C} (v : (X ⟶ X) →ₗ[ℂ] ℂ) (p : Z ⟶ X) :
    (X ⟶ Z) →ₗ[ℂ] ℂ := v.comp (Linear.rightComp ℂ X p)

include H

/-- Extract coefficients by projecting onto the orthogonal leftmost paths. -/
theorem equations (unit : 𝟙 (𝟭 C) ≠ 0) (na : 𝟙 A ≠ 0) (ny : 𝟙 Y ≠ 0) (nx : 𝟙 (A ⋙ Y) ≠ 0) :
    M.Equations := by
  obtain ⟨v₀,h₀⟩ := Module.Projective.exists_dual_eq_one ℂ unit
  obtain ⟨v₁,h₁⟩ := Module.Projective.exists_dual_eq_one ℂ na
  obtain ⟨v₂,h₂⟩ := Module.Projective.exists_dual_eq_one ℂ ny
  obtain ⟨v₃,h₃⟩ := Module.Projective.exists_dual_eq_one ℂ nx
  have t₁ : v₁ (𝟙 (A ⋙ 𝟭 C)) = 1 := h₁
  have t₂ : v₂ (𝟙 (𝟭 C ⋙ Y)) = 1 := h₂
  have t₃ : v₃ (𝟙 ((A ⋙ 𝟭 C) ⋙ Y)) = 1 := h₃
  have r₀ := H.cup (coeff v₂ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r ▷ₜ Y))
  have r₁ := H.left (coeff v₂ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.mixed.r ≫ J.cup.r ▷ₜ Y))
  have r₂ := H.left (coeff v₂ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.single.r) ▷ₜ Y ≫ A ◁ₜ J.mixed.r ≫ J.cup.r ▷ₜ Y))
  have r₃ := H.extra (coeff v₂ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r ▷ₜ Y))
  have r₄ := H.left (coeff v₂ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.single.r ▷ₜ Y ≫ J.single.r))
  have r₅ := H.centre (coeff v₃ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.unit.r) ▷ₜ Y))
  have r₆ := H.side (coeff v₂ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r ▷ₜ Y))
  have r₇ := H.top (coeff v₀ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.r) ▷ₜ Y ≫ J.cup.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r))
  have r₈ := H.top (coeff v₀ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.single.r ▷ₜ Y ≫ J.unit.r))
  have r₉ := H.bottom (coeff v₀ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.single.r ▷ₜ Y ≫ J.unit.r))
  have r₁₀ := H.off (coeff v₁ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.single.r) ▷ₜ Y ≫ A ◁ₜ J.unit.r))
  have r₁₁ := H.corner (coeff v₁ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.unit.r))
  have r₁₂ := H.off (coeff v₁ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.r) ▷ₜ Y ≫ J.fork.r ▷ₜ (Y ⋙ Y) ≫ A ◁ₜ J.unit.r))
  have r₁₃ := H.top (coeff v₀ (J.unit.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r))
  have r₁₄ := H.off (coeff v₁ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.unit.r))
  have r₁₅ := H.corner (coeff v₁ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.single.r) ▷ₜ Y ≫ A ◁ₜ J.unit.r))
  have r₁₆ := H.centre (coeff v₃ (J.unit.r ▷ₜ (Y ⋙ Y) ≫ J.mixed.r))
  have r₁₇ := H.bottom (coeff v₀ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.r) ▷ₜ Y ≫ J.cup.r ▷ₜ (Y ⋙ Y) ≫ J.unit.r))
  have r₁₈ := H.centre (coeff v₃ (J.single.r ▷ₜ (Y ⋙ Y) ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.single.r))
  have r₁₉ := H.side (coeff v₂ (J.mixed.r ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.r) ▷ₜ Y ≫ J.cup.r ▷ₜ (Y ⋙ Y) ≫ J.single.r))
  simp [coeff,← Functor.whiskerRight_comp_assoc,← Functor.whiskerLeft_comp_assoc,
    ← Functor.whiskerRight_comp,← Functor.whiskerLeft_comp,Functor.whiskerLeft_zero,
    h₀,h₂,h₃,t₁,t₂,t₃] at r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁ r₁₂ r₁₃ r₁₄ r₁₅ r₁₆ r₁₇ r₁₈ r₁₉
  constructor
  · linear_combination -r₀
  · linear_combination r₁
  · linear_combination r₂
  · linear_combination r₃
  · linear_combination -r₄
  · linear_combination -r₅
  · linear_combination -r₆
  · linear_combination r₇
  · linear_combination r₈
  · linear_combination r₉
  · linear_combination r₁₀
  · linear_combination -r₁₁
  · linear_combination r₁₂
  · linear_combination r₁₃
  · linear_combination r₁₄
  · linear_combination -r₁₅
  · linear_combination -r₁₆
  · linear_combination r₁₇
  · linear_combination -r₁₈
  · linear_combination r₁₉

end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
