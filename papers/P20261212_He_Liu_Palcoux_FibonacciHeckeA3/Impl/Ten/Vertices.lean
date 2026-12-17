/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraBlocks
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTen

/-! # Binary vertices for the rank-ten multiplication

The two rows of the multiplication table of §9 are now morphisms.
The unit has label zero. Labels one and two stand for `P = [2132]`
and `Q = [12321]`. The three possible outputs of type `QQ → Q`
use the path order of He, Liu and Palcoux.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen

open CategoryTheory MonoidalCategory Limits AlgebraBlocks
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- A list of binary vertices. Spanning and independence are not needed
to construct the algebra. -/
structure Vertices (P Q : C) where
  capP : P ⊗ P ⟶ 𝟙_ C
  capQ : Q ⊗ Q ⟶ 𝟙_ C
  c : P ⊗ P ⟶ P
  d : P ⊗ P ⟶ Q
  e : P ⊗ Q ⟶ P
  f : P ⊗ Q ⟶ Q
  g : Q ⊗ P ⟶ P
  h : Q ⊗ P ⟶ Q
  j : Q ⊗ Q ⟶ Q
  k : Q ⊗ Q ⟶ Q
  l : Q ⊗ Q ⟶ P
  m : Q ⊗ Q ⟶ Q

def summands (P Q : C) : Fin 3 → C := ![𝟙_ C, P, Q]

namespace Vertices
variable {P Q : C} (v : Vertices P Q)

/-- The product in channel coordinates with the two caps normalized. -/
def table (x : Channels ℂ) : Table (summands P Q)
  | 0, 0, 0 => (λ_ (𝟙_ C)).hom
  | 0, 1, 1 => (λ_ P).hom
  | 0, 2, 2 => (λ_ Q).hom
  | 1, 0, 1 => (ρ_ P).hom
  | 2, 0, 2 => (ρ_ Q).hom
  | 1, 1, 0 => v.capP
  | 1, 1, 1 => x.c • v.c
  | 1, 1, 2 => x.d • v.d
  | 1, 2, 1 => x.e • v.e
  | 1, 2, 2 => x.f • v.f
  | 2, 1, 1 => x.g • v.g
  | 2, 1, 2 => x.h • v.h
  | 2, 2, 0 => v.capQ
  | 2, 2, 1 => x.l • v.l
  | 2, 2, 2 => x.j • v.j + x.k • v.k + x.m • v.m
  | _, _, _ => 0

variable {B : C} (F : Frame (summands P Q) B) (x : Channels ℂ)

def unitIso (P Q : C) : summands P Q 0 ≅ 𝟙_ C := Iso.refl _

theorem left (i k : Fin 3) :
    v.table x 0 i k = (unitIso P Q).hom ▷ summands P Q i ≫
      (λ_ (summands P Q i)).hom ≫ F.inc i ≫ F.proj k := by
  by_cases h : i = k
  · subst k
    rw [F.same, Category.comp_id]
    change _ = (𝟙 (𝟙_ C)) ▷ summands P Q i ≫ _
    rw [id_whiskerRight, Category.id_comp]
    fin_cases i <;> rfl
  rw [F.diff h, comp_zero, comp_zero]
  fin_cases i <;> fin_cases k <;> first | rfl | exact (h rfl).elim

theorem right (i k : Fin 3) :
    v.table x i 0 k = summands P Q i ◁ (unitIso P Q).hom ≫
      (ρ_ (summands P Q i)).hom ≫ F.inc i ≫ F.proj k := by
  by_cases h : i = k
  · subst k
    rw [F.same, Category.comp_id]
    change _ = summands P Q i ◁ (𝟙 (𝟙_ C)) ≫ _
    rw [whiskerLeft_id, Category.id_comp]
    fin_cases i
    · exact unitors_equal
    · rfl
    · rfl
  rw [F.diff h, comp_zero, comp_zero]
  fin_cases i <;> fin_cases k <;> first | rfl | exact (h rfl).elim

theorem cross (i j : Fin 3) (h : i ≠ j) : v.table x i j 0 = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem caps (hp : v.capP ≠ 0) (hq : v.capQ ≠ 0) (i : Fin 3) (h : i ≠ 0) :
    v.table x i i 0 ≠ 0 := by
  fin_cases i
  · exact (h rfl).elim
  · exact hp
  · exact hq

end Vertices
end CatLib.MoritaClassification.RankTen
