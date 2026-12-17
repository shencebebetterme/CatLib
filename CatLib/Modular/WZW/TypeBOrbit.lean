/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:44:48 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBLetter
public import CatLib.Modular.WZW.CharacterWeights

/-! # Signed coordinate letters in type B

The adjacent reflections transpose coordinates, and the final short
root changes a single sign. The signed letters therefore form a Weyl
stable family. The same criterion will apply to the spin orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Stability of a family of integral weights under the simple reflections
implies stability under the full Weyl group. -/
theorem DynkinType.onLattice_family (t : DynkinType) {I : Type*} (d : I → Fin t.rank → ℤ)
    (hs : ∀ (i : Fin t.rank) (j : I), ∃ u, reflectedDegree (t.quantumDatum 0) i (d j) = d u)
    (w : t.WeylGroup) (j : I) :
    ∃ u, t.onLattice w (t.dynkinCoordinates.symm (d j)) = t.dynkinCoordinates.symm (d u) := by
  have step_word (l : List (Fin t.rank)) :
      ∃ u, Weyl.degree (t.quantumDatum 0) l (d j) = d u := by
    induction l with
    | nil => exact ⟨j,rfl⟩
    | cons i l ih =>
      obtain ⟨u,he⟩ := ih
      rw [Weyl.degree_cons,he]
      exact hs i u
  let := Fintype.ofFinite (t.realisation ℝ).idx
  obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word (t.base ℝ) w
  rw [← t.wordEval_unmap]
  obtain ⟨u,he⟩ := step_word (l.map (t.simpleIndex ℝ).symm)
  refine ⟨u,t.dynkinCoordinates.injective ?_⟩
  rw [t.onLattice_word 0, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]

namespace TypeB
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "J" => Bool × Fin n

private theorem reflect_eps (i j : Fin n) :
    ∃ u : J, reflectedDegree ((T).quantumDatum 0) i (eps j) = step u := by
  change ∃ u : J, eps j - eps j i • (T).cartan i = step u
  by_cases e : j = i
  · subst j
    by_cases h : i.val + 1 < n
    · let l : Fin n := ⟨i.val+1,h⟩
      refine ⟨(true,l), ?_⟩
      rw [show eps i i = 1 by simp [eps,h.ne],one_smul]
      exact sub_eq_iff_eq_add.mpr (eps_step hn i l rfl).symm
    · refine ⟨(false,i), ?_⟩
      change _ = -eps i
      have hi : i.val + 1 = n := by omega
      rw [show eps i i = 2 by simp [eps,hi,i.isLt.ne],← eps_last hn i hi,two_smul]
      abel
  by_cases he : i.val+1 = j.val
  · refine ⟨(true,i), ?_⟩
    rw [show eps j i = -1 by simp [eps,e,he],neg_one_smul,sub_neg_eq_add,eps_step hn i j he]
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

theorem onLattice_step (w : (T).WeylGroup) (j : J) :
    ∃ u : J, (T).onLattice w ((T).dynkinCoordinates.symm (step j)) =
      (T).dynkinCoordinates.symm (step u) :=
  (T).onLattice_family step (reflect_step hn) w j

theorem step_injective : Function.Injective (step (n := n)) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hi := congrFun h i
  have hj := congrFun h j
  cases s <;> cases t <;> simp [step,eps,Fin.ext_iff] at hi hj ⊢ <;> grind

theorem step_permutation (w : (T).WeylGroup) :
    ∃ e : Equiv.Perm (J), ∀ j, (T).onLattice w ((T).dynkinCoordinates.symm (step j)) =
      (T).dynkinCoordinates.symm (step (e j)) := by
  choose f hf using onLattice_step hn w
  have h : Function.Injective f := by
    intro i j e
    have a := congrArg ((T).onLattice w⁻¹) ((hf i).trans (by rw [e, ← hf]))
    rw [← onLattice_mul, inv_mul_cancel, onLattice_one, ← onLattice_mul, inv_mul_cancel,
      onLattice_one] at a
    exact step_injective ((T).dynkinCoordinates.symm.injective a)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h), hf⟩

end TypeB
end CatLib.WZW
