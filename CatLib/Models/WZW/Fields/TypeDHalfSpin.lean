/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:50:25 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDVacuum

/-! # The two type D half-spin dimensions agree -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false
local notation "P" => spin hn hk true

local notation "L" => Fin n → ℤ
local notation "O" => Weight.vacuum (T) k

def toggle (x : L) := x - doubled (U) x • eps (U)

theorem toggle_coord (x : L) (i : Fin n) :
    doubled i (toggle hn x) = if i = (U) then -doubled i x else doubled i x := by
  rw [toggle,map_sub,map_zsmul,doubled_eps hn,zsmul_eq_mul,Int.cast_id]
  split
  next h => subst i; ring
  ring

theorem toggle_twice (x : L) : toggle hn (toggle hn x) = x := by
  apply ext_doubled hn
  intro i
  rw [toggle_coord,toggle_coord]
  split <;> simp

theorem toggle_phase (x : L) :
    (T).phase k (O) ((T).dynkinCoordinates.symm (toggle hn x)) =
      (T).phase k (O) ((T).dynkinCoordinates.symm x) := by
  rw [phase_vacuum hn,phase_vacuum hn]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [toggle_coord]
  split
  next h =>
    have g := congrArg Fin.val h
    rw [Fin.val_rev] at g
    have := spinNode_true hn
    rw [show i.val = 0 by omega]
    simp
  rfl

theorem orbit_residue {s : Bool} (x : (spin hn hk s).Orbit) :
    residue 4 (boxes n true) ((T).dynkinCoordinates x.val) =
      residue 4 (boxes n true) (corner hn s) := by
  obtain ⟨_,w,rfl⟩ := x
  have d := grading_onLattice (t := T) (residue 4 (boxes n true)) (boxes_grading hn true)
    w (spin hn hk s).vector
  rwa [spin_corner,Equiv.apply_symm_apply,← spin_corner hn hk] at d

theorem toggle_exists {s : Bool} (x : (spin hn hk s).Orbit) :
    ∃ y : (spin hn hk (!s)).Orbit, (T).dynkinCoordinates y.val =
      toggle hn ((T).dynkinCoordinates x.val) := by
  let d := (T).dynkinCoordinates x.val
  have hd : InCube d := (spinPoint hn hk ⟨s,x⟩).property
  have he : InCube (toggle hn d) := by
    intro i
    rw [toggle_coord]
    have := hd i
    split <;> omega
  obtain ⟨⟨r,y⟩,hy⟩ := (spinPoint_bijective hn hk).2 ⟨_,he⟩
  have e : (T).dynkinCoordinates y.val = toggle hn d := congrArg Subtype.val hy
  have ne : r ≠ s := by
    intro eq
    have a := orbit_residue hn hk y
    rw [e,eq,← orbit_residue hn hk x] at a
    change residue 4 (boxes n true) (toggle hn d) = residue 4 (boxes n true) d at a
    rw [toggle,map_sub,map_zsmul,sub_eq_self] at a
    have h : residue 4 (boxes n true) (eps (U)) = 2 := by
      change (boxes n true (eps (U)) : ZMod 4) = _
      simp [boxes_eps hn]
    rw [h] at a
    rcases hd (U) with f|f <;> rw [f] at a <;> revert a <;> decide
  have rs : r = (!s) := by cases r <;> cases s <;> simp_all only [Bool.not_false,Bool.not_true]
  subst r
  exact ⟨y,e⟩

def toggleOrbit : (spin hn hk true).Orbit ≃ (spin hn hk false).Orbit where
  toFun x := (toggle_exists hn hk x).choose
  invFun y := (toggle_exists hn hk y).choose
  left_inv x := by
    apply Subtype.ext
    apply (T).dynkinCoordinates.injective
    exact (toggle_exists hn hk (toggle_exists hn hk x).choose).choose_spec.trans
      ((congrArg (toggle hn) (toggle_exists hn hk x).choose_spec).trans (toggle_twice hn _))
  right_inv y := by
    apply Subtype.ext
    apply (T).dynkinCoordinates.injective
    exact (toggle_exists hn hk (toggle_exists hn hk y).choose).choose_spec.trans
      ((congrArg (toggle hn) (toggle_exists hn hk y).choose_spec).trans (toggle_twice hn _))

theorem orbit_dimension (s : Bool) :
    letI := (spin hn hk s).orbitFintype
    ((spin hn hk s).qdim : ℂ) =
      ∑ x : (spin hn hk s).Orbit, (T).phase k (O) x.val := by
  let a := spin hn hk s
  let ha := spin_minuscule hn hk s
  let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
  rw [← (T).character_qdim k,← (T).character_of_weights k (a.minusculeModule ha).p a
    (a.minuscule_hasWeylCharacter ha)]
  refine sum_congr rfl fun i _ => ?_
  change (T).phase k (O) ((T).dynkinCoordinates.symm ((T).dynkinCoordinates i.val)) = _
  rw [Equiv.symm_apply_apply]

theorem spin_dimension (s : Bool) : (spin hn hk s).qdim = (spin hn hk (!s)).qdim := by
  suffices (spin hn hk true).qdim = (spin hn hk false).qdim by
    cases s
    · exact this.symm
    exact this
  let := (spin hn hk true).orbitFintype
  let := (spin hn hk false).orbitFintype
  apply Complex.ofReal_injective
  rw [orbit_dimension,orbit_dimension]
  refine Fintype.sum_equiv (toggleOrbit hn hk) _ _ fun x => ?_
  have e := toggle_phase hn (k := k) ((T).dynkinCoordinates x.val)
  rw [← (toggle_exists hn hk x).choose_spec,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e
  exact e.symm

end CatLib.WZW.TypeD
