/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:37:30 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGDimension
public import CatLib.Models.WZW.Fields.Opposition
public import CatLib.Models.WZW.Fields.TypeCFields
public import CatLib.Modular.WZW.TypeBOrbit

/-! # The six short roots constrain the G₂ vacuum stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 3*G₂.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)
local notation "J" => Bool × Fin 3
local notation "O" => Weight.vacuum G₂ k

theorem real_upper : eigenvalueField G₂ k ≤ realField (N) :=
  form.real [0,1,0,1,0,1] (by decide +kernel)

def height (j : J) : ℤ :=
  if j.1 then (position 0 j.2 : ℤ) else -(position 0 j.2 : ℤ)

theorem height_bound : ∀ j : J, -5 ≤ height j ∧ height j ≤ 5 := by decide +kernel

theorem height_cases : ∀ j : J, height j = 1 ∨ height j = -1 ∨ height j = 4 ∨
    height j = -4 ∨ height j = 5 ∨ height j = -5 := by decide +kernel

theorem step_phase (j : J) :
    G₂.phase k (O) (G₂.dynkinCoordinates.symm (step j)) = v k ^ height j := by
  rcases j with ⟨s,j⟩
  cases s
  · have neg : G₂.dynkinCoordinates.symm (-eps j) = -G₂.dynkinCoordinates.symm (eps j) := by
      have e := G₂.lattice_add 0 0
      rw [add_zero,left_eq_add] at e
      exact eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
    change G₂.phase k (O) (G₂.dynkinCoordinates.symm (-eps j)) =
      v k ^ (-(position 0 j : ℤ))
    rw [neg,zpow_neg,zpow_natCast,← letter_eq]
    exact map_inv (weightExponential G₂.levelForm.form (G₂.shiftedLevel k)
      (G₂.shiftWeight 0)) (Multiplicative.ofAdd (G₂.dynkinCoordinates.symm (eps j)))
  change letter k 0 j = v k ^ (position 0 j : ℤ)
  rw [zpow_natCast,letter_eq]

def Preserves (m e : ℕ) := ∀ i : J, ∃ j : J, (e : ℤ) * height i ≡ height j [ZMOD m]

theorem preserves (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (v k) = v k ^ e)
    (fix : ∀ a : Weight G₂ k, σ (a.qdim : ℂ) = a.qdim) :
    Preserves (N) e := by
  obtain ⟨w,h⟩ := form.orbit σ (O) (by intro a; rw [character_qdim,fix])
  intro i
  obtain ⟨j,hj⟩ := G₂.onLattice_family step (by
    change ∀ (i : Fin 2) (j : J), ∃ u : J, step j - step j i • G₂.cartan i = step u
    decide +kernel) w i
  refine ⟨j,?_⟩
  have a := h (G₂.dynkinCoordinates.symm (step i))
  rw [hj,step_phase,step_phase,map_zpow₀,g,← zpow_natCast,← zpow_mul] at a
  rw [Int.modEq_iff_dvd,← (v_primitive k).zpow_eq_one_iff_dvd,zpow_sub₀ (v_ne_zero k),
    a,div_self (zpow_ne_zero _ (v_ne_zero k))]

theorem Preserves.rigid {m e : ℕ} (h : Preserves m e) (big : 25 < m) :
    (e : ℤ) ≡ 1 [ZMOD m] ∨ (e : ℤ) ≡ -1 [ZMOD m] := by
  have small {a : ℤ} (ha : a = 20 ∨ a = -20) (j : J) (p : a ≡ height j [ZMOD m]) : False := by
    have d := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp p)
    have b := height_bound j
    have l := Nat.le_of_dvd (by omega : 0 < (height j - a).natAbs) d
    omega
  obtain ⟨j,hj⟩ := h (true,2)
  obtain ⟨y,hy⟩ := h (true,1)
  obtain ⟨z,hz⟩ := h (true,0)
  rw [show height (true,2) = 1 from rfl,mul_one] at hj
  rw [show height (true,1) = 4 from rfl] at hy
  rw [show height (true,0) = 5 from rfl] at hz
  rcases height_cases j with a|a|a|a|a|a <;> rw [a] at hj
  · exact Or.inl hj
  · exact Or.inr hj
  · exact (small (Or.inl rfl) z ((hj.symm.mul_right 5).trans hz)).elim
  · exact (small (Or.inr rfl) z ((hj.symm.mul_right 5).trans hz)).elim
  · exact (small (Or.inl rfl) y ((hj.symm.mul_right 4).trans hy)).elim
  · exact (small (Or.inr rfl) y ((hj.symm.mul_right 4).trans hy)).elim

end CatLib.WZW.TypeG
