/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:44:58 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Weights on the Haagerup H₁ fusion graph -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


abbrev Vertex := Fin 4

/-- The multiplicity-free graph of the smallest nonunit simple. -/
def Edge (x y : Vertex) : Prop := Model.haagerupH1.table x 1 y = 1

instance : DecidableRel Edge := fun x y => inferInstanceAs
  (Decidable (Model.haagerupH1.table x 1 y = 1))

theorem swap : ∀ {x y}, Edge x y → Edge y x := by decide +kernel

theorem edge_count : ∀ x y, Model.haagerupH1.table x 1 y = if Edge x y then 1 else 0 := by
  decide +kernel

/-- The self-pairing loop, with its forced quadratic equation. -/
@[ext] structure Parameter where
  a : ℂ
  sq : a^2 = a + 3

namespace Parameter
variable (p : Parameter)

def b : ℂ := p.a + 1
def c : ℂ := p.a + 2

def d : Vertex → ℂ := ![1,p.a,p.b,p.c]

theorem a_ne : p.a ≠ 0 := by
  intro h
  have r := p.sq
  rw [h] at r
  norm_num at r

theorem b_ne : p.b ≠ 0 := by
  intro h
  have v : p.a = -1 := by unfold b at h; linear_combination h
  have r := p.sq
  rw [v] at r
  norm_num at r

theorem c_ne : p.c ≠ 0 := by
  intro h
  have v : p.a = -2 := by unfold c at h; linear_combination h
  have r := p.sq
  rw [v] at r
  norm_num at r

theorem d_ne (x : Vertex) : p.d x ≠ 0 := by
  fin_cases x
  · exact one_ne_zero
  · exact p.a_ne
  · exact p.b_ne
  · exact p.c_ne

theorem b_eq : p.b = p.c - 1 := by unfold b c; ring

theorem c_sq : p.c ^ 2 = 5 * p.c - 3 := by
  unfold c
  linear_combination p.sq

theorem ac : p.a * p.c = 3 * p.b := by
  unfold b c
  linear_combination p.sq

end Parameter

end CatLib.RankFour.HaagerupH1
