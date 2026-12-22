/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:37:15 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDSpinProduct

/-! # Opposition and the real Verlinde field in even type D -/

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
variable {k : ℕ}

theorem coordinates_neg (t : DynkinType) (x : t.levelForm.lattice) :
    t.dynkinCoordinates (-x) = -t.dynkinCoordinates x := by
  have z := t.coordinates_add 0 0
  rw [add_zero,left_eq_add] at z
  exact (neg_eq_of_add_eq_zero_left (by rw [← t.coordinates_add,neg_add_cancel,z])).symm

theorem vector_opposition (i : Fin n) :
    ∃ b : Bool, (b = true → i = (U)) ∧ ∀ x : (T).levelForm.lattice,
      doubled i ((T).dynkinCoordinates ((T).onLattice (T).longest x)) =
        if b then doubled i ((T).dynkinCoordinates x)
        else -doubled i ((T).dynkinCoordinates x) := by
  obtain ⟨⟨s,j⟩,e⟩ := weyl_signed hn (T).longest i
  have h := e (T).weylVector
  have r (l : Fin n) : doubled l ((T).dynkinCoordinates (T).weylVector) =
      ((2*(n-1-l.val)+0 : ℕ) : ℤ) := by
    rw [← shift_spin hn,Pi.single_zero]
    simp [position,weylVector]
  have neg : (T).onLattice (T).longest (T).weylVector = -(T).weylVector :=
    Subtype.ext ((T).longest_weylVector)
  rw [neg,coordinates_neg,map_neg,r,r] at h
  dsimp only at h
  have ij : j=i := by split at h <;> omega
  subst j
  refine ⟨s,?_,e⟩
  intro g
  rw [ite_eq_left g] at h
  have := spinNode_true hn
  omega

theorem even_opposition (he : Even n) (x : (T).levelForm.lattice) :
    (T).onLattice (T).longest x = -x := by
  apply (T).dynkinCoordinates.injective
  rw [coordinates_neg]
  apply ext_doubled hn
  intro i
  rw [map_neg]
  obtain ⟨s,hs,e⟩ := vector_opposition hn i
  rw [e]
  cases s
  · rfl
  exfalso
  have hi := hs rfl
  subst i
  let y := (T).dynkinCoordinates.symm (corner hn true)
  have hy : (T).dynkinCoordinates y = corner hn true := Equiv.apply_symm_apply _ _
  have key : (T).dynkinCoordinates ((T).onLattice (T).longest y) = -corner hn false := by
    apply ext_doubled hn
    intro j
    rw [map_neg,corner,spin_degree hn false]
    by_cases hj : j=(U)
    · subst j
      rw [e,hy,corner,spin_degree hn true]
      simp
    obtain ⟨b,hb,d⟩ := vector_opposition hn j
    rw [d,ite_eq_right (mt hb hj),hy,corner,spin_degree hn true]
    simp [hj]
  have d := grading_onLattice (t := T) (residue 4 (boxes n true)) (boxes_grading hn true)
    (T).longest y
  rw [key,hy,map_neg,corner_residue,corner_residue] at d
  change -((n : ZMod 4)-2) = n at d
  obtain ⟨m,hm⟩ := he
  rw [hm,Nat.cast_add] at d
  generalize (m : ZMod 4) = a at d
  fin_cases a <;> revert d <;> decide

theorem charge_even (he : Even n) (a : Weight (T) k) : (T).charge k a = a := by
  apply Weight.shifted_injective
  have h := congrArg Subtype.val (even_opposition hn he ((T).charge k a).shifted)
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

local notation "κ" => shiftedLevel (T) k
open IntermediateField SlTwo

theorem even_upper (he : Even n) : eigenvalueField (T) k ≤ realField (2*κ) := by
  apply real_upper (Nat.mul_pos (by decide : 0 < 2) ((T).shiftedLevel_pos k)) _ (charge_even hn he)
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  rw [← a.actualCharacter_eq b ((T).characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [phase_eq hn]
    obtain ⟨l,hl⟩ := dot_even hn he (fun j => (b.val j : ℤ)+1) (a.alcoveModule.p.degree i)
    unfold dot at hl
    unfold position
    rw [hl,zpow_mul, zpow_ofNat,quarter_sq]
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) _

theorem even_verlinde (he : Even n) (hk' : 3 ≤ k) :
    eigenvalueField (T) k = realField (2*κ) :=
  le_antisymm (even_upper hn he) (real_lower hn hk')

end CatLib.WZW.TypeD
