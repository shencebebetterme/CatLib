/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:41:16 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDOrbit
public import CatLib.Modular.WZW.ProbeRotation
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # The vector probe and its central phase

The character is the sum of the signed letters. As a central coweight,
the vector detects the parity of the total spin coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "J" => Bool × Fin n
local notation "Z" => Fin.mk 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn)
local notation "ω" => Equiv.symm (dynkinCoordinates (T)) (eps (Z))
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

private def orbitEquiv : (J) ≃ (vector hn hk).Orbit :=
  Equiv.ofBijective (fun j => ⟨_,vector_mem hn hk j⟩) (by
    constructor
    · intro i j e
      exact step_injective ((T).dynkinCoordinates.symm.injective (congrArg Subtype.val e))
    · intro x
      obtain ⟨j,hj⟩ := vector_orbit hn hk x
      exact ⟨j,Subtype.ext ((T).dynkinCoordinates.eq_symm_apply.mpr hj).symm⟩)

theorem vector_probe (b : Fin n → ℕ) :
    (T).probeValue k (vector hn hk).integrableModule b = ∑ j, y hn k b j := by
  let a := vector hn hk
  let ha := vector_minuscule hn hk
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  let : Fintype (a.simpleModule a.realizable).Index := a.alcoveFintype
  let : Fintype (vector hn hk).Orbit := a.orbitFintype
  let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
  rw [(T).probeValue_eq]
  refine (Weight.sum_degree_iso (a.simpleIsoMinuscule a.realizable ha)
    (fun d => (T).probePhase k b ((T).dynkinCoordinates.symm d))).trans ?_
  have eq : (∑ j, y hn k b j) =
      ∑ j : J, (T).probePhase k b ((T).dynkinCoordinates.symm (step j)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => congrArg (letter hn k b j + ·) ?_
    change _ = (T).probePhase k b ((T).dynkinCoordinates.symm (-eps j))
    have h : (T).dynkinCoordinates.symm (-eps j) = -(T).dynkinCoordinates.symm (eps j) := by
      have e := (T).lattice_add 0 0
      rw [add_zero,left_eq_add] at e
      exact eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
    rw [h]
    exact (map_inv (weightExponential (T).levelForm.form ((T).shiftedLevel k)
      ((T).shiftWeight b)) (Multiplicative.ofAdd ((T).dynkinCoordinates.symm (eps j)))).symm
  rw [eq]
  symm
  refine Fintype.sum_equiv (orbitEquiv hn hk) _ _ fun j => ?_
  change _ = (T).probePhase k b ((T).dynkinCoordinates.symm
    ((T).dynkinCoordinates ((T).dynkinCoordinates.symm (step j))))
  rw [Equiv.symm_apply_apply]

theorem coweight (u : (T).levelForm.lattice) (i : Fin n) :
    ((T).rootPairing ℝ).root' ((T).simpleIndex ℝ i) u ∈ Set.range (Int.cast : ℤ → ℝ) := by
  refine ⟨(T).dynkinCoordinates u i, ?_⟩
  rw [dynkinCoordinates_apply, (T).levelForm.symmetric.eq, levelForm_simple]
  simp [d,lacing]

theorem centralPhase_vector (a : Fin n → ℕ) :
    (T).centralPhase (ω) (fun i => (a i : ℤ)) = (-1 : ℂ) ^ (a (U) + a (V)) := by
  let μ := (T).dynkinCoordinates.symm (fun i => (a i : ℤ))
  let f := (T).centralPhase μ
  have hu : (U).val + 1 = n := by simp [spinNode]; omega
  have hv : (V).val + 2 = n := by simp [spinNode]; omega
  have const (m : ℕ) (hm : m < n) : f (eps (⟨m,hm⟩ : Fin n)) = f (eps (Z)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (by omega), ← eps_step hn ⟨m,by omega⟩ ⟨m+1,hm⟩ rfl]
      exact ((T).centralPhase_add_root μ (coweight hn μ) _ _).symm
  have e : (T).centralPhase (ω) (fun i => (a i : ℤ)) = f (eps (U)) := by
    rw [const (U).val (U).isLt]
    unfold f centralPhase
    rw [(T).levelForm.symmetric.eq]
  rw [e]
  let p := fun z => (T).levelForm.form μ ((T).dynkinCoordinates.symm z)
  have root (i : Fin n) : p ((T).cartan i) = (a i : ℝ) := by
    unfold p
    rw [lattice_simple,map_smul,smul_eq_mul,← dynkinCoordinates_apply]
    simp [μ,corootScale,d,lacing]
  have h : 2 * p (eps (U)) = (a (U) : ℝ) - a (V) := by
    have s := root (U)
    have r := root (V)
    have t := congrArg p (eps_step hn (V) (U) (by omega))
    rw [← eps_last hn (V) (U) hv hu] at s
    unfold p at *
    rw [lattice_add,Submodule.coe_add,map_add] at s t
    linarith
  change Complex.exp ((p (eps (U)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
  have l := congrArg Complex.ofReal h
  push_cast at l
  rw [show (p (eps (U)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (a (U) : ℂ) * (Real.pi * Complex.I) - (a (V) : ℂ) * (Real.pi * Complex.I) by
    rw [← sub_mul,← l]; ring]
  rw [Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
    div_eq_mul_inv,← inv_pow,inv_neg_one,pow_add]

end CatLib.WZW.TypeD
