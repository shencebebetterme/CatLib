/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:57:46 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBVector
public import CatLib.Modular.WZW.TypeBOrbit

/-! # Signed coordinates and opposition in type B -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Fin n → ℤ
local notation "U" => spinNode hn

include hn in
theorem ext_doubled {x y : L} (e : ∀ j, doubled j x = doubled j y) : x=y := by
  ext j
  by_cases h : j.val+1 < n
  · let l : Fin n := ⟨j.val+1,h⟩
    have d := doubled_step x j l rfl
    rw [e,e,doubled_step y j l rfl] at d
    omega
  have hu := spinNode_last hn
  have u := e (U)
  rw [doubled_last hn,doubled_last hn] at u
  rwa [show j = (U) by omega]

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


theorem coordinates_neg (t : DynkinType) (x : t.levelForm.lattice) :
    t.dynkinCoordinates (-x) = -t.dynkinCoordinates x := by
  have z := t.coordinates_add 0 0
  rw [add_zero,left_eq_add] at z
  exact (neg_eq_of_add_eq_zero_left (by rw [← t.coordinates_add,neg_add_cancel,z])).symm


theorem opposition (x : (T).levelForm.lattice) :
    (T).onLattice (T).longest x = -x := by
  apply (T).dynkinCoordinates.injective
  rw [coordinates_neg]
  apply ext_doubled hn
  intro i
  obtain ⟨⟨s,j⟩,e⟩ := weyl_signed hn (T).longest i
  have h := e (T).weylVector
  have r (l : Fin n) : doubled l ((T).dynkinCoordinates (T).weylVector) =
      ((2*(n-1-l.val)+1 : ℕ) : ℤ) := by
    rw [← shift_zero hn]
    simp [position,weylVector]
  have neg : (T).onLattice (T).longest (T).weylVector = -(T).weylVector :=
    Subtype.ext ((T).longest_weylVector)
  rw [neg,coordinates_neg,map_neg,r,r] at h
  dsimp only at h
  rw [map_neg,e]
  cases s
  · rw [show j = i by simp only [Bool.false_eq_true,ite_false] at h; omega]
    rfl
  simp only [ite_true] at h
  omega

variable {k : ℕ}
theorem charge_eq (a : Weight (T) k) : (T).charge k a = a := by
  apply Weight.shifted_injective
  have h := congrArg Subtype.val (opposition hn ((T).charge k a).shifted)
  change (T).longest.val _ = -_ at h
  rw [charge_shifted] at h
  exact Subtype.ext (neg_injective h.symm)

theorem doubled_mod_two (x : L) (i j : Fin n) :
    (doubled i x : ZMod 2) = doubled j x := by
  simp only [doubled,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,Int.cast_mul,
    Int.cast_sub,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,show (2 : ZMod 2) = 0 by decide,ite_self]

include hn in
theorem dot_even (he : Even n) (x y : L) : 2 ∣ dot x y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [dot,Int.cast_sum]
  have h : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he)
  simp only [Int.cast_mul,fun i => doubled_mod_two x i (U),fun i => doubled_mod_two y i (U),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,h,zero_mul]


end CatLib.WZW.TypeB
