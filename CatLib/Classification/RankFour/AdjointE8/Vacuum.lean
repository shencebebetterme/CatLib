/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:54:43 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Triple
public import CatLib.FusionCategory.Center.RightVacuum

/-! # The numerical vacuum constraint for YYY -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

namespace Diagram

variable {M : Coefficients}

theorem Triple.vacuum {F G : C ⥤ C} [G.Additive] {J : Diagram F G}
    (T : J.Triple M) :
    G ◁ₜ J.unit.i ≫ J.unit.r ▷ₜ G = M.b00 • 𝟙 G := by
  have t := congrArg (fun f => f ≫ J.unit.r ▷ₜ G) T.b0
  simp [L₀,L₁,L₂,Preadditive.add_comp,Linear.smul_comp,
    ← Functor.whiskerRight_comp,single_unit,mixed_unit] at t
  exact t

end Diagram

namespace Splitting
open FusionCenter
variable (S : Splitting A Y) {M : Coefficients}

theorem vacuum_entry (H : S.diagram.Triple M) :
    (ρ_ Y).inv ≫ Y ◁ S.vacuum.i ≫ (α_ Y Y Y).inv ≫ S.vacuum.r ▷ Y ≫ (λ_ Y).hom =
    M.b00 • 𝟙 Y :=
  TensorRightComparison.vacuum_entry S.vacuum H.vacuum

theorem square_loop [Simple Y] (q : ExactPairing Y Y)
    (H : S.diagram.Triple M) (p : PivotalStructure C) :
    (M.b00 * pivotalDimension ℂ p Y)^2 = 1 :=
  TensorRightComparison.square_loop S.vacuum q H.vacuum p

end Splitting

end CatLib.RankFour.AdjointE8
