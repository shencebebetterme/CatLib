/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:31:33 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDCoordinates
public import CatLib.Modular.WZW.TypeDFilter

/-! # The two disjoint half-spin orbits form the sign cube -/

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

def corner (s : Bool) : L := Pi.single (spinNode hn s) 1
def cube (s : Finset (Fin n)) : L := corner hn true - ∑ j ∈ s, eps j

def InCube (x : L) := ∀ j, doubled j x = 1 ∨ doubled j x = -1

theorem cube_coord (s : Finset (Fin n)) (i : Fin n) :
    doubled i (cube hn s) = if i ∈ s then -1 else 1 := by
  rw [cube,map_sub,map_sum,corner,spin_degree hn true]
  simp [doubled_eps hn]
  split <;> simp

theorem cube_iff (x : L) : InCube x ↔ ∃ s, x = cube hn s := by
  constructor
  · intro h
    refine ⟨univ.filter (fun i => doubled i x = -1),ext_doubled hn fun i => ?_⟩
    rw [cube_coord]
    rcases h i with e|e <;> simp [e]
  · rintro ⟨s,rfl⟩ i
    rw [cube_coord]
    split <;> simp

theorem cube_inj : Function.Injective (cube hn) := by
  intro s t h
  ext i
  have e := congrArg (doubled i) h
  rw [cube_coord,cube_coord] at e
  split_ifs at e <;> tauto

theorem corner_cube (s : Bool) : InCube (corner hn s) := by
  intro i
  rw [corner,spin_degree hn s]
  split <;> simp

theorem cube_stable (w : (T).WeylGroup) (x : (T).levelForm.lattice)
    (h : InCube ((T).dynkinCoordinates x)) :
    InCube ((T).dynkinCoordinates ((T).onLattice w x)) := by
  intro i
  obtain ⟨j,hj⟩ := weyl_signed hn w i
  rw [hj]
  have := h j.2
  split <;> omega

theorem cube_dominant {x : L} (h : InCube x) (dom : ∀ j, 0 ≤ x j) :
    ∃ s, x = corner hn s := by
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  have good (i : Fin n) (ne : i ≠ (U)) : doubled i x = 1 := by
    have nn : 0 ≤ doubled i x := by
      simp only [doubled,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      apply sum_nonneg
      intro j _
      apply mul_nonneg _ (dom j)
      split_ifs <;> omega
    exact (h i).resolve_right (by omega)
  rcases h (U) with e|e
  · refine ⟨true,ext_doubled hn fun i => ?_⟩
    rw [corner,spin_degree hn true]
    by_cases hi : i=(U)
    · simp [hi,e]
    simp [good i hi]
  · refine ⟨false,ext_doubled hn fun i => ?_⟩
    rw [corner,spin_degree hn false]
    by_cases hi : i=(U)
    · simp [hi,e]
    simp [hi,good i hi]

theorem corner_residue (s : Bool) :
    residue 4 (boxes n true) (corner hn s) = if s then (n : ZMod 4) else n-2 := by
  have hu := spinNode_true hn
  have hv := spinNode_false hn
  change (boxes n true (corner hn s) : ZMod 4) = _
  simp [boxes,corner,row,Pi.single_apply]
  cases s <;> simp [boxEntry,
    show ¬ (U).val+2 < n by omega,hu,hv,
    show (V).val+1 ≠ n by omega]

theorem corner_separate (w : (T).WeylGroup) {s t : Bool}
    (e : (T).onLattice w ((T).dynkinCoordinates.symm (corner hn s)) =
      (T).dynkinCoordinates.symm (corner hn t)) : s=t := by
  have d := grading_onLattice (t := T) (residue 4 (boxes n true)) (boxes_grading hn true)
    w ((T).dynkinCoordinates.symm (corner hn s))
  rw [e,Equiv.apply_symm_apply,Equiv.apply_symm_apply,corner_residue,corner_residue] at d
  have ne : (n : ZMod 4) - 2 ≠ n := fun h => (by decide : (2 : ZMod 4) ≠ 0)
    (sub_eq_self.mp h)
  cases s <;> cases t
  · rfl
  · exact False.elim (ne d.symm)
  · exact False.elim (ne d)
  · rfl

end CatLib.WZW.TypeD
