/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:49:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBRegion
public import CatLib.Modular.WZW.TypeBOrbit

/-! # Possible weights of the type B vector module

The dominant weights satisfy the column bounds of size one. The only
possible orbits are therefore the signed coordinate letters and zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "J" => Bool × Fin n
local notation "A" => vector hn hk
local notation "X" => Weight.alcoveModule (A)

theorem vector_degree (i : Fin n) (hi : i.val = 0) : (A).degree = step (true,i) := by
  ext j
  simp only [Weight.degree,vector,rank,Pi.single_apply,step,ite_true,eps,Fin.ext_iff]
  split_ifs <;> omega

theorem step_ne_zero (j : J) : step j ≠ 0 := by
  rintro h
  have e := congrFun h j.2
  rcases j with ⟨_ | _,i⟩ <;> simp [step,eps] at e <;> split at e <;> omega

private theorem dominant_step (j : J) (h : ∀ i, 0 ≤ step j i) :
    (A).degree = step j := by
  rcases j with ⟨_ | _,j⟩
  · have := h j
    simp [step,eps] at this
    split at this <;> omega
  · apply vector_degree hn hk
    by_contra he
    let i : Fin n := ⟨j.val-1, by omega⟩
    have e := h i
    have ne : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
    simp [step,eps,ne,show j.val = i.val+1 by dsimp [i]; omega] at e

theorem vector_orbit (x : (A).Orbit) :
    ∃ j : J, (T).dynkinCoordinates x.val = step j := by
  obtain ⟨_,w,rfl⟩ := x
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := onLattice_step hn w (true,z)
  rw [← vector_degree hn hk z rfl] at hj
  refine ⟨j,?_⟩
  change (T).dynkinCoordinates ((T).onLattice w
    ((T).dynkinCoordinates.symm (A).degree)) = _
  rw [hj, Equiv.apply_symm_apply]

theorem vector_mem (j : J) :
    (T).dynkinCoordinates.symm (step j) ∈ Set.range (A).translate := by
  obtain ⟨w,hw,_⟩ := (T).dominant_representative ((T).dynkinCoordinates.symm (step j))
  obtain ⟨u,he⟩ := onLattice_step hn w j
  rw [he, Equiv.apply_symm_apply] at hw
  rw [← dominant_step hn hk u hw] at he
  refine ⟨w⁻¹, ?_⟩
  change (T).onLattice w⁻¹ ((T).dynkinCoordinates.symm (A).degree) = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

theorem vector_region : Region 1 (A).degree := by
  let z : Fin n := ⟨0,by omega⟩
  rw [vector_degree hn hk z rfl]
  change Region 1 (eps z)
  rw [Region,first_eps hn,boxes_eps hn,ite_eq_left rfl]
  decide

theorem vector_support (i : (X).Index) :
    (X).p.degree i = 0 ∨ ∃ j : J, (X).p.degree i = step j := by
  let x := (T).dynkinCoordinates.symm ((X).p.degree i)
  obtain ⟨w,hd,-⟩ := (T).dominant_representative x
  let d := (T).dynkinCoordinates ((T).onLattice w x)
  obtain ⟨e,he⟩ := (T).onLattice_word_exists k (X) (A).alcoveModule_integral w
  obtain ⟨u,hu⟩ := degree_of_proj (A).integrableModule (he i)
    ((map_ne_zero_iff e e.injective).mpr ((X).p.basis.ne_zero i))
  change (X).p.degree u = d at hu
  have h := region_basis hn (A) (vector_region hn hk) u
  let a := fun l => (d l).toNat
  have ha : (fun l => (a l : ℤ)) = d := funext fun l => Int.toNat_of_nonneg (hd l)
  rw [hu,← ha] at h
  obtain ⟨m,_,hm,he'⟩ := region_label hn 1 a h
  rw [he'] at ha
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
  · left
    have hd : d = 0 := by rw [← ha]; ext l; simp [exteriorLabel]
    have hz : (T).dynkinCoordinates 0 = 0 := by
      apply add_left_cancel (a := (T).dynkinCoordinates 0)
      rw [← (T).coordinates_add,add_zero,add_zero]
    have hy : (T).onLattice w x = 0 := (T).dynkinCoordinates.injective (hd.trans hz.symm)
    have hx : x = 0 := Subtype.ext (w.val.injective
      ((congrArg Subtype.val hy).trans (map_zero w.val).symm))
    rw [← (T).dynkinCoordinates.apply_symm_apply ((X).p.degree i),show
      (T).dynkinCoordinates.symm ((X).p.degree i) = 0 from hx,hz]
  · right
    have hd : d = (A).degree := by
      rw [← ha]
      ext l
      simp only [Weight.degree,vector,rank,Pi.single_apply,exteriorLabel,Fin.ext_iff]
      split_ifs <;> omega
    have hx : x ∈ Set.range (A).translate := by
      refine ⟨w⁻¹, ?_⟩
      change (T).onLattice w⁻¹ ((T).dynkinCoordinates.symm (A).degree) = _
      rw [← hd,show d = (T).dynkinCoordinates ((T).onLattice w x) from rfl,
        Equiv.symm_apply_apply,← onLattice_mul,inv_mul_cancel,onLattice_one]
    obtain ⟨j,hj⟩ := vector_orbit hn hk ⟨x,hx⟩
    exact ⟨j, ((T).dynkinCoordinates.apply_symm_apply _).symm.trans hj⟩

end CatLib.WZW.TypeB
