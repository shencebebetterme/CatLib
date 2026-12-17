/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:04:37 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Charge

/-! # The two vector strands at the weight ρ in G₂, level four -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Target := Fin 9
abbrev Path := Fin 6

def target : Target → Label :=
  ![empty, vector, ⟨![0,2],by decide⟩,extra,⟨![0,4],by decide⟩,
    ⟨![1,0],by decide⟩,⟨![1,1],by decide⟩,⟨![1,2],by decide⟩,⟨![2,0],by decide⟩]

def rho := target 6
def pathTarget : Path → Target := ![2,3,5,6,7,8]
def nb (i : Path) := target (pathTarget i)
def active (a : Target) (i : Path) : Prop := Adj (nb i) (target a)
instance (a : Target) (i : Path) : Decidable (active a i) := by unfold active; infer_instance

def b (i : Path) := (nb i).twist / rho.twist
def u (a : Target) := (target a).twist / rho.twist
def e0 := q^36
def e1 := q^18
def skein (z : ℂ) := z - (q^2 - 1) - q^2 * z⁻¹
def D (a : Target) : ℂ := dim (target a)

def supported (a : Target) (C : Matrix Path Path ℂ) : Prop :=
  ∀ i j, (¬active a i ∨ ¬active a j) → C i j = 0
def minor (P : Matrix Path Path ℂ) : Prop :=
  ∀ i j k l, P i j * P k l = P i l * P k j

/-- The two crossings and their vacuum and vector spectral projections.
An absent path corresponds to a zero row and a zero column. -/
structure Annulus where
  C : Target → Matrix Path Path ℂ
  Ci : Target → Matrix Path Path ℂ
  P0 : Target → Matrix Path Path ℂ
  P1 : Target → Matrix Path Path ℂ
  supp : ∀ a, supported a (C a)
  supp0 : ∀ a, supported a (P0 a)
  supp1 : ∀ a, supported a (P1 a)
  inv : ∀ a i j, Ci a i j = b i * b j / u a * C a i j
  mul : ∀ a i j, (C a * Ci a) i j = if i = j ∧ active a i then 1 else 0
  rel : ∀ a i j, C a i j - q^2 * Ci a i j =
    (if i = j ∧ active a i then q^2 - 1 else 0) +
      skein e0 * P0 a i j + skein e1 * P1 a i j
  eigen : ∀ a, C a * P1 a = e1 • P1 a
  rank0 : ∀ a, minor (P0 a)
  rank1 : ∀ a, minor (P1 a)
  zero0 : ∀ a, a ≠ 6 → P0 a = 0
  zero1 : ∀ a, (∀ i, pathTarget i ≠ a) → P1 a = 0
  orth : P1 6 * P0 6 = 0
  trace0 : ∀ i, D 6 * P0 6 i i * D 1 = D (pathTarget i)
  trace1 : ∀ i, ∑ a, D a * P1 a i i = D (pathTarget i)
  symm : ∀ i j, P0 6 j i * P1 6 i j = P0 6 i j * P1 6 j i

end CatLib.WZW.ExceptionalFour
