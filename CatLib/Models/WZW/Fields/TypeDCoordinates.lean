/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:29:46 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDPhase
public import CatLib.Modular.WZW.TypeDOrbit

/-! # Doubled orthogonal coordinates and the type D weight pairing -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Fin n → ℤ
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

include hn in
theorem ext_doubled {x y : L} (e : ∀ j, doubled j x = doubled j y) : x=y := by
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  have aux (j : Fin n) (hj : j.val+1 < n) : x j = y j := by
    let l : Fin n := ⟨j.val+1,hj⟩
    have d := doubled_step x j l rfl
    rw [e,e,doubled_step y j l rfl] at d
    omega
  ext j
  by_cases h : j.val+1 < n
  · exact aux j h
  have u := e (U)
  rw [doubled_last,doubled_last,aux (V) (by omega)] at u
  rw [show j = (U) by omega]
  omega

theorem spin_degree (s : Bool) :
    let d := (Pi.single (spinNode hn s) 1 : Fin n → ℤ)
    ∀ i : Fin n, doubled i d = if i = (U) ∧ s = false then -1 else 1 := by
  intro d i
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  cases s <;> simp only [d,doubled,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_apply,mul_ite,
    mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,and_true] <;> split_ifs <;> first | omega | grind

include hn in
theorem expansion (x : L) :
    ∑ j, doubled j x • eps j = x+x := by
  apply ext_doubled hn
  intro i
  simp only [map_sum,map_zsmul]
  simp only [doubled_eps hn,zsmul_eq_mul,Int.cast_id,map_add,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

def dot (x y : L) : ℤ := ∑ i, doubled i x * doubled i y

theorem four_pair (x y : L) :
    4 * pair hn x y = (dot x y : ℝ) := by
  have e := congrArg (pair hn x) (expansion hn y)
  rw [map_add,map_sum] at e
  calc
    _ = 2 * ∑ j, pair hn x (doubled j y • eps j) := by rw [e]; ring
    _ = _ := by
      rw [mul_sum,dot,Int.cast_sum]
      apply sum_congr rfl
      intro j _
      rw [map_zsmul,zsmul_eq_mul,Int.cast_mul,← pair_eps hn x]
      ring

theorem weyl_signed (w : (T).WeylGroup) (i : Fin n) :
    ∃ j : Bool × Fin n, ∀ x : (T).levelForm.lattice,
    doubled i ((T).dynkinCoordinates ((T).onLattice w x)) =
      if j.1 then doubled j.2 ((T).dynkinCoordinates x)
      else -doubled j.2 ((T).dynkinCoordinates x) := by
  obtain ⟨⟨s,j⟩,e⟩ := onLattice_step hn w⁻¹ (true,i)
  refine ⟨(s,j),fun x => ?_⟩
  let d := (T).dynkinCoordinates.symm (eps i)
  have h : (T).levelForm.form (w.val x) d =
      (T).levelForm.form x ((T).dynkinCoordinates.symm (step (s,j))) := by
    rw [← e]
    have t := (T).levelForm.invariant w x ((w⁻¹).val d)
    rw [show w.val ((w⁻¹).val d) = d from w.val.apply_symm_apply _] at t
    exact t
  have p : pair hn ((T).dynkinCoordinates ((T).onLattice w x)) (eps i) =
      pair hn ((T).dynkinCoordinates x) (step (s,j)) := by
    simp only [pair, AddMonoidHom.coe_mk,ZeroHom.coe_mk,Equiv.symm_apply_apply]
    exact h
  apply Int.cast_injective (α := ℝ)
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_neg,← pair_eps hn,p] <;>
    simp [step]

end CatLib.WZW.TypeD
