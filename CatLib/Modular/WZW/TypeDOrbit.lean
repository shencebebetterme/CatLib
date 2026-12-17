/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:29:51 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDLetter
public import CatLib.Modular.WZW.CharacterWeights

/-! # The signed vector orbit in type D

The simple reflections preserve the signed coordinate letters. Only the
first positive letter is dominant, so all letters lie in the vector orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "J" => Bool × Fin n

private theorem eps_self (i : Fin n) : eps i i = 1 := by
  simp only [eps]
  split_ifs <;> omega

private theorem reflect_eps (i j : Fin n) :
    ∃ u : J, reflectedDegree ((T).quantumDatum 0) i (eps j) = step u := by
  change ∃ u : J, eps j - eps j i • (T).cartan i = step u
  by_cases e : j = i
  · subst j
    rw [eps_self i, one_smul]
    by_cases h : i.val + 1 < n
    · let l : Fin n := ⟨i.val+1,h⟩
      refine ⟨(true,l), ?_⟩
      exact sub_eq_iff_eq_add.mpr (eps_step hn i l rfl).symm
    · let l : Fin n := ⟨n-2,by omega⟩
      refine ⟨(false,l), ?_⟩
      change _ = -eps l
      rw [← eps_last hn l i (by dsimp [l]; omega) (by omega)]
      abel
  by_cases he : i.val+1 = j.val
  · refine ⟨(true,i), ?_⟩
    have a : eps j i = -1 := by
      simp only [eps,Fin.ext_iff]
      split_ifs <;> omega
    rw [a, neg_one_smul, sub_neg_eq_add, eps_step hn i j he]
    rfl
  by_cases hl : i.val+1 = n ∧ j.val+2 = n
  · refine ⟨(false,i), ?_⟩
    change _ = -eps i
    rw [show eps j i = 1 by simp [eps,e,hl,j.isLt.ne], one_smul, ← eps_last hn j i hl.2 hl.1]
    abel
  refine ⟨(true,j), ?_⟩
  rw [show eps j i = 0 by simp [eps,e,Ne.symm he,hl], zero_smul, sub_zero]
  rfl

theorem reflect_step (i : Fin n) (j : J) :
    ∃ u : J, reflectedDegree ((T).quantumDatum 0) i (step j) = step u := by
  rcases j with ⟨_ | _,j⟩
  · obtain ⟨⟨s,l⟩,he⟩ := reflect_eps hn i j
    refine ⟨(!s,l), ?_⟩
    have e : reflectedDegree ((T).quantumDatum 0) i (step (false,j)) =
        -reflectedDegree ((T).quantumDatum 0) i (eps j) := by
      ext m
      simp [reflectedDegree, step, sub_eq_add_neg, add_comm]
    rw [e,he]
    cases s <;> simp [step]
  · exact reflect_eps hn i j

private theorem step_word (l : List (Fin n)) (j : J) :
    ∃ u : J, Weyl.degree ((T).quantumDatum 0) l (step j) = step u := by
  induction l with
  | nil => exact ⟨j,rfl⟩
  | cons i l ih =>
    obtain ⟨u,he⟩ := ih
    rw [Weyl.degree_cons,he]
    exact reflect_step hn i u

theorem onLattice_step (w : (T).WeylGroup) (j : J) :
    ∃ u : J, (T).onLattice w ((T).dynkinCoordinates.symm (step j)) =
      (T).dynkinCoordinates.symm (step u) := by
  let := Fintype.ofFinite ((T).realisation ℝ).idx
  obtain ⟨w,rfl⟩ := (T).weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word ((T).base ℝ) w
  rw [← (T).wordEval_unmap]
  obtain ⟨u,he⟩ := step_word hn (l.map ((T).simpleIndex ℝ).symm) j
  refine ⟨u,(T).dynkinCoordinates.injective ?_⟩
  rw [(T).onLattice_word 0, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]

theorem step_injective : Function.Injective (step (n := n)) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hi := congrFun h i
  have hj := congrFun h j
  cases s <;> cases t <;> simp [step, eps, Fin.ext_iff] at hi hj ⊢ <;>
    grind

theorem step_permutation (w : (T).WeylGroup) :
    ∃ e : Equiv.Perm (J), ∀ j, (T).onLattice w ((T).dynkinCoordinates.symm (step j)) =
      (T).dynkinCoordinates.symm (step (e j)) := by
  choose f hf using onLattice_step hn w
  have h : Function.Injective f := by
    intro i j e
    have a := congrArg ((T).onLattice w⁻¹) ((hf i).trans
      (by rw [e, ← hf]))
    rw [← onLattice_mul, inv_mul_cancel, onLattice_one, ← onLattice_mul, inv_mul_cancel,
      onLattice_one] at a
    exact step_injective ((T).dynkinCoordinates.symm.injective a)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h), hf⟩

theorem vector_degree (j : Fin n) (hj : j.val = 0) :
    (vector hn hk).degree = step (true,j) := by
  ext i
  change ((Pi.single (⟨0,by omega⟩ : Fin n) 1 : Fin n → ℕ) i : ℤ) = eps j i
  simp only [Pi.single_apply, eps, Fin.ext_iff]
  split_ifs <;> omega

private theorem dominant_step (j : J) (h : ∀ i, 0 ≤ step j i) :
    (vector hn hk).degree = step j := by
  rcases j with ⟨_ | _,j⟩
  · have := h j
    simp [step,eps_self] at this
  · apply vector_degree hn hk
    by_contra he
    let i : Fin n := ⟨j.val-1, by omega⟩
    have e := h i
    have ne : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
    simp [step,eps,ne,show j.val = i.val+1 by dsimp [i]; omega,
      show i.val+1 ≠ n by dsimp [i]; omega] at e

theorem vector_orbit (x : (vector hn hk).Orbit) :
    ∃ j : J, (T).dynkinCoordinates x.val = step j := by
  obtain ⟨_,w,rfl⟩ := x
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := onLattice_step hn w (true,z)
  rw [← vector_degree hn hk z rfl] at hj
  refine ⟨j,?_⟩
  change (T).dynkinCoordinates ((T).onLattice w
    ((T).dynkinCoordinates.symm (vector hn hk).degree)) = _
  rw [hj, Equiv.apply_symm_apply]

theorem vector_mem (j : J) :
    (T).dynkinCoordinates.symm (step j) ∈ Set.range (vector hn hk).translate := by
  obtain ⟨w,hw,_⟩ := (T).dominant_representative ((T).dynkinCoordinates.symm (step j))
  obtain ⟨u,he⟩ := onLattice_step hn w j
  rw [he, Equiv.apply_symm_apply] at hw
  rw [← dominant_step hn hk u hw] at he
  refine ⟨w⁻¹, ?_⟩
  change (T).onLattice w⁻¹ ((T).dynkinCoordinates.symm (vector hn hk).degree) = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

end CatLib.WZW.TypeD
