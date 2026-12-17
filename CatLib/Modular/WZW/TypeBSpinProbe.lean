/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:48:25 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBSpinOrbit
public import CatLib.Modular.WZW.TypeBPhase
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Product formula for the spin probe

The highest spin degree is half the sum of the positive coordinate
letters. Each negative sign replaces one half-letter by its inverse.
Summing over all sign subsets gives the character of the spin simple
at an arbitrary shifted weight, including the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
local notation "κ" => shiftedLevel (T) k
local notation "L" => Fin n → ℤ

theorem spin_top_phase (a : Fin n → ℕ) :
    (T).probePhase k a ((T).dynkinCoordinates.symm (spin hn hk).degree) =
      ∏ j, halfLetter hn k a j := by
  let x : L := fun i => (a i : ℤ) + 1
  have h := congrArg (pair hn x) (spin_twice hn hk)
  rw [map_add,map_sum] at h
  have e : ∑ j, (position hn a j : ℝ) = 4 * pair hn x (spin hn hk).degree := by
    change (∑ j, (doubled j x : ℝ)) = _
    simp_rw [← pair_eps hn]
    rw [← mul_sum,← h]
    ring
  have he := congrArg Complex.ofReal e
  push_cast at he
  change Complex.exp ((pair hn x (spin hn hk).degree / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
  simp only [halfLetter,← Complex.exp_sum, ← sum_div, ← sum_mul,he]
  congr 1
  push_cast
  rw [← div_div]
  ring

include hk in
theorem spin_phase (a : Fin n → ℕ) (s : Finset (Fin n)) :
    (T).probePhase k a ((T).dynkinCoordinates.symm (spinDegree hn s)) =
      (∏ j, halfLetter hn k a j) * ∏ j ∈ s, (letter hn k a j)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => rw [spinDegree_empty hn hk, spin_top_phase, prod_empty, mul_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_comm (letter hn k a i)⁻¹,← mul_assoc,← ih,← div_eq_mul_inv]
    let x : L := fun i => (a i : ℤ) + 1
    let z := 2 * (Real.pi : ℂ) * Complex.I
    have e : spinDegree hn (insert i s) = spinDegree hn s - eps i := by
      rw [spinDegree,spinDegree,sum_insert hi]
      abel
    change Complex.exp ((pair hn x (spinDegree hn (insert i s)) / κ : ℝ) * z) =
      Complex.exp ((pair hn x (spinDegree hn s) / κ : ℝ) * z) /
        Complex.exp ((pair hn x (eps i) / κ : ℝ) * z)
    rw [e, map_sub, sub_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

theorem spin_probe (a : Fin n → ℕ) :
    (T).probeValue k (spin hn hk).integrableModule a =
      ∏ j, (halfLetter hn k a j + (halfLetter hn k a j)⁻¹) := by
  let b := spin hn hk
  let hb := spin_minuscule hn hk
  let : Fintype b.integrableModule.obj.Index := b.alcoveFintype
  let : Fintype (b.simpleModule b.realizable).Index := b.alcoveFintype
  let : Fintype (spin hn hk).Orbit := b.orbitFintype
  let : Fintype (b.minusculeModule hb).Index := b.orbitFintype
  rw [(T).probeValue_eq]
  refine (Weight.sum_degree_iso (b.simpleIsoMinuscule b.realizable hb)
    (fun d => (T).probePhase k a ((T).dynkinCoordinates.symm d))).trans ?_
  have factor (j : Fin n) :
      halfLetter hn k a j + (halfLetter hn k a j)⁻¹ =
        halfLetter hn k a j * (1 + (letter hn k a j)⁻¹) := by
    have h : halfLetter hn k a j ≠ 0 := Complex.exp_ne_zero _
    rw [← halfLetter_sq, mul_add, mul_one, pow_two, mul_inv,← mul_assoc, mul_inv_cancel₀ h,one_mul]
  simp_rw [factor]
  rw [prod_mul_distrib, prod_one_add, powerset_univ, mul_sum]
  symm
  refine Fintype.sum_equiv (spinEquiv hn hk) _ _ fun s => ?_
  change _ = (T).probePhase k a ((T).dynkinCoordinates.symm
    ((T).dynkinCoordinates ((T).dynkinCoordinates.symm (spinDegree hn s))))
  rw [Equiv.symm_apply_apply,spin_phase hn hk]

end CatLib.WZW.TypeB
