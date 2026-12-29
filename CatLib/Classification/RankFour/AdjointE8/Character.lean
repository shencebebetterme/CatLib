/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:44:16 +08:00
-/
module

public import CatLib.Models.RankFour.DimensionOrbits
public import CatLib.FusionCategory.Grothendieck.TablePivotal
public import CatLib.FusionCategory.Grothendieck.TableLabels
import Mathlib.Tactic.LinearCombination

/-! # The character field of the adjoint E₈ ring

A generator of the cyclic quartic character orbit acts integrally on
the four basis coordinates. After dividing by the formal codegree this
gives a signed integral transformation of restriction vectors from the
center. The formulas use an arbitrary character, with no choice of real
embedding or sign convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionCenter ModelDimension Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Values on labels 1, 2 and 3 respectively. -/
structure Character where
  a : ℂ
  x : ℂ
  y : ℂ
  aa : a * a = 1 + a
  ax : a * x = x + y
  ay : a * y = x
  xx : x * x = 1 + a + 3 * x + 2 * y
  xy : x * y = a + 2 * x + y
  yy : y * y = 1 + x + y

namespace Character

section Category
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = Model.adjointE8.table)

def ofTable (v : PivotalStructure C) : Character := by
  let d (i : Fin 4) := pivotalDimension ℂ v (e i).rep
  have u : d 0 = 1 := by
    unfold d
    rw [(Model.adjointE8.table_laws.simple_labels ℂ e h).1]
    exact pivotalDimension_unit_class ℂ v
  have m (i j : Fin 4) : d i * d j = ∑ k, (Model.adjointE8.table i j k : ℂ) * d k := by
    rw [← h]
    exact categoryTable_pivotal ℂ v e i j
  refine ⟨d 1,d 2,d 3,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [m,Fin.sum_univ_four,u]
    norm_num [Model.table,selfDualTable,Matrix.cons_val]

end Category

variable (p : Character)

/-- The Casimir value in a form linear in the character coordinates. -/
def D : ℂ := 4 + 2*p.a + 4*p.x + 3*p.y

theorem dimension : p.D = 1 + p.a^2 + p.x^2 + p.y^2 := by
  unfold D
  linear_combination -p.aa - p.xx - p.yy

private theorem square : p.D^2 = 45 + 60*p.a + 165*p.x + 105*p.y := by
  unfold D
  linear_combination 4 * p.aa + 16 * p.ax + 12 * p.ay + 16 * p.xx + 24 * p.xy + 9 * p.yy

private theorem cube : p.D^3 = 1275 + 2025*p.a + 5925*p.x + 3675*p.y := by
  rw [pow_succ',p.square]
  unfold D
  linear_combination 120 * p.aa + 570 * p.ax + 390 * p.ay + 660 * p.xx + 915 * p.xy + 315 * p.yy

theorem root : aeval p.D (principal .adjointE8) = 0 := by
  simp only [principal,map_add,map_sub,map_neg,map_mul,map_pow,aeval_X,map_ofNat]
  rw [show p.D^4 = p.D * p.D^3 from pow_succ' _ _,p.cube,p.square]
  unfold D
  linear_combination 4050 * p.aa + 19950 * p.ax + 13425 * p.ay +
    23700 * p.xx + 32475 * p.xy + 11025 * p.yy

theorem nonzero : p.D ≠ 0 := by
  intro eq
  have h := p.root
  simp only [principal,map_add,map_sub,map_neg,map_mul,map_pow,aeval_X,map_ofNat,eq] at h
  norm_num at h

/-- A cyclic generator, before normalization by the codegree. -/
def next : Character where
  a := 1 - p.a
  x := 1 - p.a - p.x + 2*p.y
  y := 1 - p.x + p.y
  aa := by linear_combination p.aa
  ax := by linear_combination p.aa + p.ax - 2*p.ay
  ay := by linear_combination p.ax - p.ay
  xx := by linear_combination p.aa + 2*p.ax - 4*p.ay + p.xx - 4*p.xy + 4*p.yy
  xy := by linear_combination p.ax - p.ay + p.xx - 3*p.xy + 2*p.yy
  yy := by linear_combination p.xx - 2*p.xy + p.yy

theorem coordinates :
    15*p.a = 270 - 210*p.D + 41*p.D^2 - p.D^3 ∧
    75*p.x = 825 - 525*p.D + 85*p.D^2 - 2*p.D^3 ∧
    75*p.y = -2100 + 1425*p.D - 250*p.D^2 + 6*p.D^3 := by
  rw [p.cube,p.square]
  unfold D
  constructor
  · ring
  constructor <;> ring

/-- A single automorphism acts on all three nontrivial entries. -/
theorem move :
    ∃ σ : ℂ ≃+* ℂ, σ p.a = 1-p.a ∧ σ p.x = 1-p.a-p.x+2*p.y ∧ σ p.y = 1-p.x+p.y := by
  obtain ⟨σ,eq⟩ := principal_conjugate _ p.root p.next.root
  have a := congrArg σ p.coordinates.1
  have x := congrArg σ p.coordinates.2.1
  have y := congrArg σ p.coordinates.2.2
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,eq,
    ← p.next.coordinates.1,← p.next.coordinates.2.1,← p.next.coordinates.2.2] at a x y
  exact ⟨σ.toRingEquiv,mul_left_cancel₀ (by norm_num : (15:ℂ) ≠ 0) a,
    mul_left_cancel₀ (by norm_num : (75:ℂ) ≠ 0) x,
    mul_left_cancel₀ (by norm_num : (75:ℂ) ≠ 0) y⟩

end Character
end CatLib.RankFour.AdjointE8
