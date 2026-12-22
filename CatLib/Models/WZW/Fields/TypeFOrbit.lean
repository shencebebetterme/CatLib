/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:46:19 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFDimension
public import CatLib.Models.WZW.Fields.TypeGOrbit

/-! # The action of a vacuum stabilizer on the short roots of F₄ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 2*F₄.shiftedLevel k
local notation "X" => vector hk
open SlTwo (realField)
local notation "J" => Bool × Fin 12
local notation "O" => Weight.vacuum F₄ k

theorem real_upper : eigenvalueField F₄ k ≤ realField (N) :=
  form.real [0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3] (by decide +kernel)

def height (j : J) : ℤ :=
  if j.1 then (heights j.2 : ℤ) else -(heights j.2 : ℤ)

theorem height_bound : ∀ j : J, -11 ≤ height j ∧ height j ≤ 11 := by decide +kernel

theorem multiplier : ∀ j : J, height j = 1 ∨ height j = -1 ∨
    ∃ i : J, 12 ≤ (height j * height i).natAbs ∧ (height j * height i).natAbs ≤ 22 := by
  decide +kernel

theorem step_phase (j : J) :
    F₄.phase k (O) (F₄.dynkinCoordinates.symm (step j)) = v k ^ height j := by
  unfold height
  simp only [← heights_eq]
  rcases j with ⟨s,j⟩
  cases s
  · have neg : F₄.dynkinCoordinates.symm (-eps j) = -F₄.dynkinCoordinates.symm (eps j) := by
      have e := F₄.lattice_add 0 0
      rw [add_zero,left_eq_add] at e
      exact eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
    change F₄.phase k (O) (F₄.dynkinCoordinates.symm (-eps j)) =
      v k ^ (-(position 0 j : ℤ))
    rw [neg,zpow_neg,zpow_natCast,← letter_eq]
    exact map_inv (weightExponential F₄.levelForm.form (F₄.shiftedLevel k)
      (F₄.shiftWeight 0)) (Multiplicative.ofAdd (F₄.dynkinCoordinates.symm (eps j)))
  change letter k 0 j = v k ^ (position 0 j : ℤ)
  rw [zpow_natCast,letter_eq]

def Preserves (m e : ℕ) := ∀ i : J, ∃ j : J, (e : ℤ) * height i ≡ height j [ZMOD m]

theorem preserves (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (v k) = v k ^ e)
    (fix : ∀ a : Weight F₄ k, σ (a.qdim : ℂ) = a.qdim) :
    Preserves (N) e := by
  obtain ⟨w,h⟩ := form.orbit σ (O) (by intro a; rw [character_qdim,fix])
  intro i
  obtain ⟨j,hj⟩ := F₄.onLattice_family step (by
    change ∀ (i : Fin 4) (j : J), ∃ u : J, step j - step j i • F₄.cartan i = step u
    decide +kernel) w i
  refine ⟨j,?_⟩
  have a := h (F₄.dynkinCoordinates.symm (step i))
  rw [hj,step_phase,step_phase,map_zpow₀,g,← zpow_natCast,← zpow_mul] at a
  rw [Int.modEq_iff_dvd,← (v_primitive k).zpow_eq_one_iff_dvd,zpow_sub₀ (v_ne_zero k),
    a,div_self (zpow_ne_zero _ (v_ne_zero k))]


theorem Preserves.rigid {m e : ℕ} (h : Preserves m e) (big : 33 < m) :
    (e : ℤ) ≡ 1 [ZMOD m] ∨ (e : ℤ) ≡ -1 [ZMOD m] := by
  obtain ⟨j,hj⟩ := h (true,11)
  rw [show height (true,11) = 1 from rfl,mul_one] at hj
  rcases multiplier j with a|a|⟨i,lo,hi⟩
  · exact Or.inl (a ▸ hj)
  · exact Or.inr (a ▸ hj)
  obtain ⟨l,hl⟩ := h i
  have d := Int.natAbs_dvd_natAbs.mpr
    (Int.modEq_iff_dvd.mp ((hj.symm.mul_right (height i)).trans hl))
  have b := height_bound l
  have le := Nat.le_of_dvd (by omega : 0 < (height l - height j * height i).natAbs) d
  omega

end CatLib.WZW.TypeF
