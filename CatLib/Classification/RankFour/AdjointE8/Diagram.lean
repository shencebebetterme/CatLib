/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:08 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Coefficients
public import CatLib.CategoryTheory.Linear.Whiskering

/-! # Translation diagrams for the adjoint E₈ generators

The endofunctors A and Y act on the right. Composition is strict,
so all parenthesizations represent the same functor. A diagram
consists of the six inclusions and their split projections. The
overlap matrices compare inclusions into the same triple composite. -/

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

structure Diagram (A Y : C ⥤ C) where
  cup : Retract (𝟭 C) (A ⋙ A)
  fork : Retract A (A ⋙ A)
  pass : A ⋙ Y ≅ Y ⋙ A
  unit : Retract (𝟭 C) (Y ⋙ Y)
  single : Retract Y (Y ⋙ Y)
  mixed : Retract (A ⋙ Y) (Y ⋙ Y)
  cup_fork : cup.i ≫ fork.r = 0
  fork_cup : fork.i ≫ cup.r = 0
  totalA : cup.r ≫ cup.i + fork.r ≫ fork.i = 𝟙 _
  unit_single : unit.i ≫ single.r = 0
  unit_mixed : unit.i ≫ mixed.r = 0
  single_unit : single.i ≫ unit.r = 0
  single_mixed : single.i ≫ mixed.r = 0
  mixed_unit : mixed.i ≫ unit.r = 0
  mixed_single : mixed.i ≫ single.r = 0
  totalY : unit.r ≫ unit.i + single.r ≫ single.i + mixed.r ≫ mixed.i = 𝟙 _

namespace Diagram
variable {A Y : C ⥤ C} (J : Diagram A Y)

/-- The central crossing resolves both ways through AA and YY. -/
structure Central (z : ℂ) : Prop where
  vacuum : Y ◁ₜ J.cup.i = J.cup.i ▷ₜ Y ≫ A ◁ₜ J.pass.hom ≫ J.pass.hom ▷ₜ A
  split : J.pass.hom ≫ Y ◁ₜ J.fork.i = J.fork.i ▷ₜ Y ≫ A ◁ₜ J.pass.hom ≫ J.pass.hom ▷ₜ A
  double : A ◁ₜ J.unit.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ J.pass.hom = J.unit.i ▷ₜ A
  trivalent : A ◁ₜ J.single.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ J.pass.hom =
    J.pass.hom ≫ J.single.i ▷ₜ A
  scalar : J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ J.pass.hom =
    (z^2) • (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.pass.hom ≫ J.mixed.i ▷ₜ A)
  edge : J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ J.pass.hom =
    z • (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.pass.hom ≫ J.mixed.i ▷ₜ A)

/-- Normalized Fibonacci change of basis on AAA. -/
structure Golden (a : ℂ) : Prop where
  unit : J.cup.i ≫ A ◁ₜ J.fork.i = J.cup.i ≫ J.fork.i ▷ₜ A
  move : A ◁ₜ J.cup.i =
    a • (show A ⟶ (A ⋙ A) ⋙ A from J.cup.i ▷ₜ A) + a • (J.fork.i ≫ J.fork.i ▷ₜ A)
  stay : J.fork.i ≫ A ◁ₜ J.fork.i =
    (show A ⟶ (A ⋙ A) ⋙ A from J.cup.i ▷ₜ A) + (-a) • (J.fork.i ≫ J.fork.i ▷ₜ A)

/-- Inclusions from Y, reducing the first pair. -/
def L₀ : Y ⟶ Y ⋙ Y ⋙ Y := J.unit.i ▷ₜ Y
def L₁ : Y ⟶ Y ⋙ Y ⋙ Y := J.single.i ≫ J.single.i ▷ₜ Y
def L₂ : Y ⟶ Y ⋙ Y ⋙ Y := J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y

/-- Inclusions from AY, reducing the first pair. -/
def K₀ : A ⋙ Y ⟶ Y ⋙ Y ⋙ Y := J.mixed.i ≫ J.single.i ▷ₜ Y
def K₁ : A ⋙ Y ⟶ Y ⋙ Y ⋙ Y := A ◁ₜ J.single.i ≫ J.mixed.i ▷ₜ Y
def K₂ : A ⋙ Y ⟶ Y ⋙ Y ⋙ Y := J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y

/-- Move the central letter into place after resolving the second pair. -/
def cross : A ⋙ Y ⋙ Y ⟶ Y ⋙ Y ⋙ Y := J.pass.hom ▷ₜ Y ≫ Y ◁ₜ J.mixed.i

/-- The eight columns for YYY. -/
structure Triple (M : Coefficients) : Prop where
  unit : J.unit.i ≫ Y ◁ₜ J.single.i = M.e • (J.unit.i ≫ J.single.i ▷ₜ Y)
  scalar : A ◁ₜ J.unit.i ≫ J.cross = M.h • (A ◁ₜ J.unit.i ≫ J.mixed.i ▷ₜ Y)
  b0 : Y ◁ₜ J.unit.i = M.b00 • J.L₀ + M.b01 • J.L₁ + M.b02 • J.L₂
  b1 : J.single.i ≫ Y ◁ₜ J.single.i = M.b10 • J.L₀ + M.b11 • J.L₁ + M.b12 • J.L₂
  b2 : J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.cross =
    M.b20 • J.L₀ + M.b21 • J.L₁ + M.b22 • J.L₂
  c0 : J.mixed.i ≫ Y ◁ₜ J.single.i = M.c00 • J.K₀ + M.c01 • J.K₁ + M.c02 • J.K₂
  c1 : A ◁ₜ J.single.i ≫ J.cross = M.c10 • J.K₀ + M.c11 • J.K₁ + M.c12 • J.K₂
  c2 : J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.cross =
    M.c20 • J.K₀ + M.c21 • J.K₁ + M.c22 • J.K₂

structure Recouples (M : Coefficients) : Prop extends J.Central M.z, J.Golden M.a where
  triple : J.Triple M

end Diagram

end CatLib.RankFour.AdjointE8
