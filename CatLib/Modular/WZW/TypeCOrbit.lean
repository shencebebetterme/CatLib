/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:55 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCLetter
public import CatLib.Modular.WZW.MinusculeCriterion
public import CatLib.Modular.WZW.CharacterWeights

/-! # The signed vector orbit in type C

The simple reflections preserve the signed coordinate letters. Only the
first positive letter is dominant, so all letters lie in the vector orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "J" => Bool × Fin n

/-- Positive and negative letters, with `true` for the positive sign. -/
def step (j : J) : Fin n → ℤ := if j.1 then eps j.2 else -eps j.2

theorem vector_minuscule : (exterior hn hk 1).IsMinuscule := by
  let z : Fin n := ⟨0,by omega⟩
  rw [Weight.minuscule_iff, Weight.dualLevel, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · change (C n hn).dualMark z * exteriorLabel 1 z ≤ 1
    simp [dualMark, langlandsDual, dualNode, mark, comark, corootScale, d, lacing,
      exteriorLabel, z, show 1 ≠ n by omega]
  · intro i _ hi
    have e : i.val ≠ 0 := fun h => hi (Fin.ext h)
    change _ * exteriorLabel 1 i = 0
    simp [exteriorLabel,e]

private theorem reflect_eps (i j : Fin n) :
    ∃ u : J, reflectedDegree ((T).quantumDatum 0) i (eps j) = step u := by
  change ∃ u : J, eps j - eps j i • (T).cartan i = step u
  by_cases e : j = i
  · subst j
    rw [show eps i i = 1 by simp [eps], one_smul]
    by_cases h : i.val + 1 < n
    · let l : Fin n := ⟨i.val+1,h⟩
      refine ⟨(true,l), ?_⟩
      exact sub_eq_iff_eq_add.mpr (eps_step hn i l rfl).symm
    · refine ⟨(false,i), ?_⟩
      change _ = -eps i
      rw [← eps_last hn i (by omega)]
      abel
  by_cases he : i.val+1 = j.val
  · refine ⟨(true,i), ?_⟩
    rw [show eps j i = -1 by simp [eps,e,he], neg_one_smul, sub_neg_eq_add, eps_step hn i j he]
    rfl
  refine ⟨(true,j), ?_⟩
  rw [show eps j i = 0 by simp [eps,e,Ne.symm he], zero_smul, sub_zero]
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
    split_ifs at hi hj <;> omega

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
    (exterior hn hk 1).degree = step (true,j) := by
  ext i
  change (exteriorLabel 1 i : ℤ) = eps j i
  simp only [exteriorLabel, eps, Fin.ext_iff]
  split_ifs <;> omega

private theorem dominant_step (j : J) (h : ∀ i, 0 ≤ step j i) :
    (exterior hn hk 1).degree = step j := by
  rcases j with ⟨_ | _,j⟩
  · have := h j
    simp [step,eps] at this
  · apply vector_degree hn hk
    by_contra he
    let i : Fin n := ⟨j.val-1, by omega⟩
    have e := h i
    have ne : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
    simp [step,eps,ne,show j.val = i.val+1 by dsimp [i]; omega] at e

theorem vector_orbit (x : (exterior hn hk 1).Orbit) :
    ∃ j : J, (T).dynkinCoordinates x.val = step j := by
  obtain ⟨_,w,rfl⟩ := x
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := onLattice_step hn w (true,z)
  rw [← vector_degree hn hk z rfl] at hj
  refine ⟨j,?_⟩
  change (T).dynkinCoordinates ((T).onLattice w
    ((T).dynkinCoordinates.symm (exterior hn hk 1).degree)) = _
  rw [hj, Equiv.apply_symm_apply]

theorem vector_mem (j : J) :
    (T).dynkinCoordinates.symm (step j) ∈ Set.range (exterior hn hk 1).translate := by
  obtain ⟨w,hw,_⟩ := (T).dominant_representative ((T).dynkinCoordinates.symm (step j))
  obtain ⟨u,he⟩ := onLattice_step hn w j
  rw [he, Equiv.apply_symm_apply] at hw
  rw [← dominant_step hn hk u hw] at he
  refine ⟨w⁻¹, ?_⟩
  change (T).onLattice w⁻¹ ((T).dynkinCoordinates.symm (exterior hn hk 1).degree) = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

end CatLib.WZW.TypeC
