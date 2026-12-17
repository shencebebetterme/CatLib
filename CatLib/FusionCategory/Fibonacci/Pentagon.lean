/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:48:39 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Local

/-! # The pentagon on four copies of a generator

Take the coefficient of one left-associated tree in a right-associated
tree. Only the splittings involving the generator enter this calculation.
The labels need not exhaust the simple objects of the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {I : Type} [Fintype I] {V : I → C} {x : I}

/-- Trivalent inclusions and an expansion of each right-associated tree. -/
structure Chart (V : I → C) where
  inc : ∀ i j k, V k ⟶ V i ⊗ V j
  proj : ∀ i j k, V i ⊗ V j ⟶ V k
  off : ∀ i j k l, k ≠ l → inc i j k ≫ proj i j l = 0
  F : I → I → I → I → I → I → ℂ
  move : ∀ i j k w y, inc i y w ≫ V i ◁ inc j k y ≫ (α_ _ _ _).inv =
    ∑ u, F i j k w y u • (inc u k w ≫ inc i j u ▷ V k)

namespace Chart
variable (D : Chart V) (x w : I)
local notation "X" => V x

def left (i j : I) : V w ⟶ ((X ⊗ X) ⊗ X) ⊗ X :=
  D.inc j x w ≫ D.inc i x j ▷ X ≫ (D.inc x x i ▷ X) ▷ X

def right (y z : I) : V w ⟶ ((X ⊗ X) ⊗ X) ⊗ X :=
  D.inc x z w ≫ X ◁ D.inc x y z ≫ X ◁ (X ◁ D.inc x x y) ≫
    (α_ X X (X ⊗ X)).inv ≫ (α_ (X ⊗ X) X X).inv

private theorem bottom (i y : I) :
    (D.inc i y w ≫ D.inc x x i ▷ V y) ≫ (X ⊗ X) ◁ D.inc x x y ≫
      (α_ (X ⊗ X) X X).inv =
    ∑ j, D.F i x x w y j • D.left x w i j := by
  trans (D.inc i y w ≫ V i ◁ D.inc x x y ≫ (α_ _ _ _).inv) ≫ (D.inc x x i ▷ X) ▷ X
  · rw [Category.assoc,← whisker_exchange_assoc]
    monoidal
  rw [D.move]
  simp only [Preadditive.sum_comp,Linear.smul_comp,Category.assoc,left]

private theorem short (y z : I) :
    D.right x w y z =
    ∑ i, D.F x x y w z i • ∑ j, D.F i x x w y j • D.left x w i j := by
  trans (D.inc x z w ≫ X ◁ D.inc x y z ≫ (α_ _ _ _).inv) ≫
    (X ⊗ X) ◁ D.inc x x y ≫ (α_ (X ⊗ X) X X).inv
  · unfold right
    monoidal
  rw [D.move]
  simp only [Preadditive.sum_comp,Linear.smul_comp,bottom]

private theorem top (k j : I) :
    (D.inc j x w ≫ D.inc x k j ▷ X) ≫ (X ◁ D.inc x x k) ▷ X ≫ (α_ X X X).inv ▷ X =
    ∑ i, D.F x x x j k i • D.left x w i j := by
  trans D.inc j x w ≫ (D.inc x k j ≫ X ◁ D.inc x x k ≫ (α_ _ _ _).inv) ▷ X
  · monoidal
  rw [D.move]
  simp only [sum_whiskerRight,MonoidalLinear.smul_whiskerRight,
    Preadditive.comp_sum,Linear.comp_smul,comp_whiskerRight,left]

private theorem middle (k z : I) :
    D.inc x z w ≫ X ◁ (D.inc k x z ≫ D.inc x x k ▷ X) ≫
      (α_ X (X ⊗ X) X).inv ≫ (α_ X X X).inv ▷ X =
    ∑ j, D.F x k x w z j • ∑ i, D.F x x x j k i • D.left x w i j := by
  trans (D.inc x z w ≫ X ◁ D.inc k x z ≫ (α_ _ _ _).inv) ≫
      (X ◁ D.inc x x k) ▷ X ≫ (α_ X X X).inv ▷ X
  · monoidal
  rw [D.move]
  simp only [Preadditive.sum_comp,Linear.smul_comp,top]

private theorem long (y z : I) :
    D.right x w y z =
    ∑ k, D.F x x x z y k • ∑ j, D.F x k x w z j •
      ∑ i, D.F x x x j k i • D.left x w i j := by
  trans D.inc x z w ≫ X ◁ (D.inc x y z ≫ X ◁ D.inc x x y ≫ (α_ _ _ _).inv) ≫
    (α_ X (X ⊗ X) X).inv ≫ (α_ X X X).inv ▷ X
  · unfold right
    monoidal
  rw [D.move]
  simp only [whiskerLeft_sum,MonoidalLinear.whiskerLeft_smul,Preadditive.sum_comp,
    Linear.smul_comp,Preadditive.comp_sum,Linear.comp_smul,middle]

def read (i j : I) : ((X ⊗ X) ⊗ X) ⊗ X ⟶ V w :=
  (D.proj x x i ▷ X) ▷ X ≫ D.proj i x j ▷ X ≫ D.proj j x w

variable {x w} {i j : I}

private theorem entry (hi : D.inc x x i ≫ D.proj x x i = 𝟙 _)
    (hj : D.inc i x j ≫ D.proj i x j = 𝟙 _) (hw : D.inc j x w ≫ D.proj j x w = 𝟙 _)
    (p q : I) : D.left x w p q ≫ D.read x w i j = if p = i ∧ q = j then 𝟙 _ else 0 := by
  simp only [left,read,Category.assoc,← comp_whiskerRight_assoc,← comp_whiskerRight]
  by_cases a : p = i
  · subst p
    simp only [hi,id_whiskerRight,Category.id_comp]
    by_cases b : q = j
    · subst q
      simp [hj,hw]
    simp [D.off _ _ _ _ b,b]
  simp [D.off _ _ _ _ a,a]

/-- Compare the two routes around the categorical pentagon. -/
theorem pentagon [Simple (V w)] (hi : D.inc x x i ≫ D.proj x x i = 𝟙 _)
    (hj : D.inc i x j ≫ D.proj i x j = 𝟙 _) (hw : D.inc j x w ≫ D.proj j x w = 𝟙 _)
    (y z : I) :
    D.F x x y w z i * D.F i x x w y j =
    ∑ k, D.F x x x z y k * (D.F x k x w z j * D.F x x x j k i) := by
  have h := ((D.short x w y z).symm.trans (D.long x w y z)) =≫ D.read x w i j
  simp only [Preadditive.sum_comp,Linear.smul_comp,D.entry hi hj hw] at h
  apply smul_left_injective ℂ (id_nonzero (V w))
  simpa [ite_and,smul_ite,smul_smul,Finset.sum_smul] using h

end Chart
end CatLib.Fibonacci
