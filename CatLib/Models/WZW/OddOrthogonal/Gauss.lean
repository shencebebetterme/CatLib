/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:51:18 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticPhase.Translate
public import CatLib.Models.WZW.OddOrthogonal.Parameters
public import CatLib.Modular.WZW.ModularRelation
public import CatLib.Models.WZW.Fields.TypeBCoordinates

/-! # The level Gauss sum in type B at level 2n+1

Average over rectangular translates of each lattice point. No choice of
a fundamental region for the coroot lattice is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset QuadraticPhase Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Fin n → ℤ
local notation "G" => LevelGroup (T) (K)
local notation "g" => gaussian (T) (K)
local notation "O" => Weight.vacuum (T) (K)
local instance gaussLevelFintype : Fintype (G) := (T).groupFintype (K)
local notation "J" => Fin n → ZMod (4*(2*n))

def periodPoint (x : L) : G :=
  Submodule.Quotient.mk ((T).dynkinCoordinates.symm x)

def move (u : J) : L := ∑ j, (u j).val • eps j

include hn in
theorem doubled_move (u : J) (i : Fin n) :
    doubled i (move u) = 2 * (u i).val := by
  simp only [move,map_sum,map_nsmul,doubled_eps hn]
  simp [mul_ite]
  ring

theorem move_value (x : L) (u : J) :
    g (periodPoint hn x + periodPoint hn (move u)) =
      ∏ j, translate (2*n) (doubled j x) (u j) := by
  let y := x + move u
  change g (Submodule.Quotient.mk
    ((T).dynkinCoordinates.symm x + (T).dynkinCoordinates.symm (move u))) = _
  rw [← lattice_add,gaussian_mk,odd_shift]
  change exp ((pair hn y y / ↑(4*n) : ℝ) * (Real.pi * I)) = _
  have e : pair hn y y = (dot y y : ℝ) / 4 := by linarith [four_pair hn y y]
  rw [e,dot]
  simp only [translate,← exp_sum,Int.cast_sum,Int.cast_mul,show y=x+move u from rfl,
    map_add,doubled_move hn]
  push_cast
  simp only [Finset.sum_div,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem move_phase [NeZero (4*(2*n))] (a : G) :
    ∑ u : J, g (a + periodPoint hn (move u)) =
      I^n * conj (∑ u : J, g (a + periodPoint hn (move u))) := by
  induction a using Submodule.Quotient.induction_on with | _ x =>
  let d := (T).dynkinCoordinates x
  have e : (Submodule.Quotient.mk x : G) = periodPoint hn d := by
    simp [periodPoint,d]
  rw [e]
  simp_rw [move_value hn d]
  rw [← Fintype.prod_sum (fun j => translate (2*n) (doubled j d)),map_prod]
  conv_lhs => arg 2; ext j; rw [translate_phase]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem level_phase : ∑ a, g a = I^n * conj (∑ a, g a) := by
  have : NeZero (4*(2*n)) := ⟨by omega⟩
  have c : (Fintype.card (J) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∑ a, ∑ u : J, g (a + periodPoint hn (move u)) =
      (Fintype.card (J) : ℂ) * ∑ a, g a := by
    rw [sum_comm]
    simp_rw [show ∀ u : J, ∑ a, g (a + periodPoint hn (move u)) = ∑ a, g a from
      fun u => Equiv.sum_comp (Equiv.addRight (periodPoint hn (move u))) (g)]
    simp
  have h := sum_congr (rfl : (univ : Finset (G)) = univ) fun a _ => move_phase hn a
  rw [← mul_sum,← map_sum,e,map_mul,map_natCast,mul_left_comm (I^n)] at h
  exact mul_left_cancel₀ c h

end CatLib.WZW.TypeB
