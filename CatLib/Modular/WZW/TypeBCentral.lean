/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:54:35 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBReflection
public import CatLib.Modular.WZW.TypeBPhase
public import CatLib.Modular.WZW.FirstWallSteps
public import CatLib.Modular.WZW.ProbeTrace

/-! # The type B vector current detects spin parity -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "V" => vector hn (k := 1) le_rfl
local notation "U" => spinNode hn
local notation "Z" => Fin.mk 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
local notation "ω" => Equiv.symm (dynkinCoordinates (T)) (eps (Z))

theorem coweight (i : Fin n) :
    ((T).rootPairing ℝ).root' ((T).simpleIndex ℝ i) (ω) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have h := (T).dynkinCoordinates_apply (ω) i
  rw [Equiv.apply_symm_apply, (T).levelForm.symmetric.eq, levelForm_simple] at h
  refine ⟨eps (Z) i, ?_⟩
  by_cases e : i.val+1 = n
  · have z : eps (Z) i = 0 := by
      simp [eps,Fin.ext_iff,show 0 ≠ i.val by omega]
    rw [z,Int.cast_zero] at h ⊢
    simp only [d,lacing,e,ite_true] at h
    norm_num at h
    linarith
  · simpa [d,lacing,e] using h

theorem centralPhase_vector (a : Fin n → ℕ) :
    (T).centralPhase (ω) (fun i => (a i : ℤ)) = (-1 : ℂ) ^ a (U) := by
  let x := fun i => (a i : ℤ)
  have parity (m : ℕ) (j : Fin n) (hj : n ≤ j.val+m) :
      ∃ r : ℤ, doubled j x = 2*r + a (U) := by
    induction m generalizing j with
    | zero => omega
    | succ m ih =>
      by_cases e : j = (U)
      · exact ⟨0,by rw [e,doubled_last]; simp [x]⟩
      have := spinNode_last hn
      let l : Fin n := ⟨j.val+1,by omega⟩
      obtain ⟨r,hr⟩ := ih l (by dsimp [l]; omega)
      exact ⟨r+x j,by have := doubled_step x j l rfl; omega⟩
  obtain ⟨r,hr⟩ := parity n (Z) (by omega)
  have e := congrArg Complex.ofReal (pair_eps hn x (Z))
  rw [hr] at e
  push_cast at e
  rw [centralPhase, (T).levelForm.symmetric.eq]
  change Complex.exp ((pair hn x (eps (Z)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [show (pair hn x (eps (Z)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (r : ℂ) * (2 * Real.pi * Complex.I) + (a (U) : ℂ) * (Real.pi * Complex.I) by
    linear_combination (Real.pi * Complex.I) * e]
  rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,one_mul,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]

theorem closed_rotation (a : Weight (T) 2) :
    (T).probeValue 1 (a.closedModule le_rfl) (V).val =
      (-1 : ℂ) ^ a.val (U) * (T).probeValue 1 (a.closedModule le_rfl) 0 := by
  obtain ⟨w,hw⟩ := rotation hn 1
  rw [← centralPhase_vector hn a.val]
  have : Simple (a.closedModule le_rfl) := a.simple_closed le_rfl
  exact (T).probeValue_rotation 1 (a.closedModule le_rfl) a.val _ (a.closedVector_highest le_rfl)
    w _ (coweight hn) hw

end CatLib.WZW.TypeB
