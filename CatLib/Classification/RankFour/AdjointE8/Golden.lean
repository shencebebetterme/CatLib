/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:57:13 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Splitting

/-! # The Fibonacci recoupling in the regular action -/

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

namespace Splitting
variable (S : Splitting A Y)
local notation "U" => atom A
local notation "UU" => prod U U
local notation "UUU" => prod UU U
local notation "UUU'" => prod U UU

theorem golden {a : ℂ}
    (e : S.fib.cup ≫ A ◁ S.fib.tr ≫ (α_ A A A).inv = S.fib.cup ≫ S.fib.tr ▷ A)
    (l : S.fib.r = a • S.fib.l + a • S.fib.ll)
    (r : S.fib.rr = S.fib.l + (-a) • S.fib.ll) :
    S.diagram.Golden a := by
  constructor
  · have eq := congrArg (transport (unit C) UUU) e
    rw [← compose _ UU,← compose _ UUU',association_inv,← left,← compose _ UU,
      ← right,Category.comp_id] at eq
    exact eq
  · have eq := congrArg (transport U UUU) l
    unfold Fibonacci.Split.r Fibonacci.Split.l Fibonacci.Split.ll at eq
    rw [← compose _ (prod U (unit C)),← compose _ UUU',association_inv,← left,
      right_unit_inv,add,smul,smul,← compose _ (prod (unit C) U),left_unit_inv,
      ← right,← compose _ UU,← right] at eq
    simp only [Category.id_comp,Category.comp_id] at eq
    exact eq
  · have eq := congrArg (transport U UUU) r
    unfold Fibonacci.Split.rr Fibonacci.Split.l Fibonacci.Split.ll at eq
    rw [← compose _ UU,← compose _ UUU',association_inv,← left,
      add,smul,← compose _ (prod (unit C) U),left_unit_inv,← right,
      ← compose _ UU,← right] at eq
    simp only [Category.id_comp,Category.comp_id] at eq
    exact eq

end Splitting

end CatLib.RankFour.AdjointE8
