/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:51:22 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # Independence of the left paths on YYY -/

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
namespace Diagram
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  {A Y : C ⥤ C} (J : Diagram A Y) [Y.Additive]

attribute [local simp] cup_fork fork_cup unit_single unit_mixed single_unit
  single_mixed mixed_unit mixed_single

omit [Linear ℂ C] [Y.Additive] in
theorem nonzero_unit (n : 𝟙 (𝟭 C) ≠ 0) :
    J.unit.i ≫ J.single.i ▷ₜ Y ≠ 0 := by
  intro h
  apply n
  simpa [← Functor.whiskerRight_comp_assoc] using
    congrArg (fun f => f ≫ J.single.r ▷ₜ Y ≫ J.unit.r) h

omit [Linear ℂ C] [Y.Additive] in
theorem nonzero_scalar (n : 𝟙 A ≠ 0) :
    A ◁ₜ J.unit.i ≫ J.mixed.i ▷ₜ Y ≠ 0 := by
  intro h
  apply n
  change 𝟙 (A ⋙ 𝟭 C) = 0
  simpa [← Functor.whiskerRight_comp_assoc,← Functor.whiskerLeft_comp] using
    congrArg (fun f => f ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.unit.r) h

theorem independentL (n : 𝟙 Y ≠ 0)
    (a b c : ℂ) (h : a • J.L₀ + b • J.L₁ + c • J.L₂ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e := congrArg (fun f => f ≫ J.unit.r ▷ₜ Y) h
  have d := congrArg (fun f => f ≫ J.single.r ▷ₜ Y ≫ J.single.r) h
  have g := congrArg (fun f => f ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.mixed.r ≫ J.cup.r ▷ₜ Y) h
  simp [L₀,L₁,L₂,Preadditive.add_comp,Linear.smul_comp,
    ← Functor.whiskerRight_comp_assoc,← Functor.whiskerLeft_comp_assoc,
    ← Functor.whiskerRight_comp] at e d g
  exact ⟨e.resolve_right n,d.resolve_right n,g.resolve_right n⟩

theorem independentK (n : 𝟙 (A ⋙ Y) ≠ 0)
    (a b c : ℂ) (h : a • J.K₀ + b • J.K₁ + c • J.K₂ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e := congrArg (fun f => f ≫ J.single.r ▷ₜ Y ≫ J.mixed.r) h
  have d := congrArg (fun f => f ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.single.r) h
  have g := congrArg (fun f => f ≫ J.mixed.r ▷ₜ Y ≫ A ◁ₜ J.mixed.r ≫ J.fork.r ▷ₜ Y) h
  simp [K₀,K₁,K₂,Preadditive.add_comp,Linear.smul_comp,
    ← Functor.whiskerRight_comp_assoc,← Functor.whiskerLeft_comp_assoc,
    ← Functor.whiskerRight_comp,← Functor.whiskerLeft_comp,Functor.whiskerLeft_zero] at e d g
  exact ⟨e.resolve_right n,d.resolve_right n,g.resolve_right n⟩

end Diagram

end CatLib.RankFour.AdjointE8
