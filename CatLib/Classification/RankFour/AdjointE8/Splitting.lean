/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:50:54 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram
public import CatLib.CategoryTheory.Monoidal.TensorRightMaps

/-! # The right regular action on the two generating objects -/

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

/-- Three decompositions giving the normal forms 1, A, Y and AY. -/
structure Splitting (A Y : C) where
  fib : Fibonacci.Split A
  pass : A ⊗ Y ≅ Y ⊗ A
  square : Y ⊗ Y ≅ ((𝟙_ C) ⊞ Y) ⊞ (A ⊗ Y)

namespace Splitting
variable (S : Splitting A Y)

def vacuum : Retract (𝟙_ C) (Y ⊗ Y) where
  i := biprod.inl ≫ biprod.inl ≫ S.square.inv
  r := S.square.hom ≫ biprod.fst ≫ biprod.fst
  retract := by simp

def single : Retract Y (Y ⊗ Y) where
  i := biprod.inr ≫ biprod.inl ≫ S.square.inv
  r := S.square.hom ≫ biprod.fst ≫ biprod.snd
  retract := by simp

def mixed : Retract (A ⊗ Y) (Y ⊗ Y) where
  i := biprod.inr ≫ S.square.inv
  r := S.square.hom ≫ biprod.snd
  retract := by simp

theorem total : S.vacuum.r ≫ S.vacuum.i + S.single.r ≫ S.single.i +
    S.mixed.r ≫ S.mixed.i = 𝟙 _ := by
  dsimp [vacuum,single,mixed]
  simp only [Category.assoc,← Preadditive.comp_add]
  rw [← Category.assoc biprod.fst biprod.inl,← Category.assoc biprod.snd biprod.inr,
    ← Preadditive.add_comp,biprod.total,Category.id_comp,
    ← Category.assoc biprod.fst biprod.inl,← Category.assoc biprod.snd biprod.inr,
    ← Preadditive.add_comp,biprod.total]
  simp

/-- Split projections and all orthogonality relations survive passage to the regular action. -/
def diagram : Diagram (tensorRight A) (tensorRight Y) where
  cup := retract (unit C) (prod (atom A) (atom A)) ⟨S.fib.cup,S.fib.cap,S.fib.cup_cap⟩
  fork := retract (atom A) (prod (atom A) (atom A)) ⟨S.fib.tr,S.fib.mul,S.fib.tr_mul⟩
  pass := iso (prod (atom A) (atom Y)) (prod (atom Y) (atom A)) S.pass
  unit := retract (unit C) (prod (atom Y) (atom Y)) S.vacuum
  single := retract (atom Y) (prod (atom Y) (atom Y)) S.single
  mixed := retract (prod (atom A) (atom Y)) (prod (atom Y) (atom Y)) S.mixed
  cup_fork := by simp [retract,compose,S.fib.cup_mul]
  fork_cup := by simp [retract,compose,S.fib.tr_cap]
  totalA := by simp only [retract,compose,← add,S.fib.total,identity]
  unit_single := by simp [retract,compose,vacuum,single]
  unit_mixed := by simp [retract,compose,vacuum,mixed]
  single_unit := by simp [retract,compose,single,vacuum]
  single_mixed := by simp [retract,compose,single,mixed]
  mixed_unit := by simp [retract,compose,mixed,vacuum]
  mixed_single := by simp [retract,compose,mixed,single]
  totalY := by simp only [retract,compose,← add,S.total,identity]

end Splitting

end CatLib.RankFour.AdjointE8
