/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:03:49 +08:00
-/
module

public import CatLib.Models.WZW.Fields.SignedHeight
public import CatLib.Models.WZW.Fields.TypeE8Two
public import CatLib.Modular.WZW.TypeE8RootOrbit

/-! # The height multiplicities constrain the E₈ vacuum stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000
local notation "O" => Weight.vacuum E₈ k

def heights : Fin 120 → ℕ :=
  ![29,28,27,26,25,24,23,23,22,22,21,21,20,20,19,19,19,18,18,18,17,17,17,17,16,16,16,16,15,15,
    15,15,14,14,14,14,13,13,13,13,13,12,12,12,12,12,11,11,11,11,11,11,10,10,10,10,10,10,9,9,
    9,9,9,9,8,8,8,8,8,8,7,7,7,7,7,7,7,6,6,6,6,6,6,6,5,5,5,5,5,5,
    5,4,4,4,4,4,4,4,3,3,3,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]

theorem heights_eq : ∀ j : Fin 120, position 0 j = heights j := by decide +kernel

theorem heights_bound : ∀ j, 0 < heights j ∧ heights j < 30 := by decide +kernel

def freq (a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = 1 then 8 else if a ≤ 7 then 7 else if a ≤ 11 then 6
  else if a ≤ 13 then 5 else if a ≤ 17 then 4 else if a ≤ 19 then 3 else if a ≤ 23 then 2
  else if a ≤ 29 then 1 else 0

theorem freq_eq (a : ℕ) : (∑ i, if heights i = a then 1 else 0) = freq a := by
  by_cases h : a < 30
  · have table : ∀ i : Fin 30, (List.ofFn fun j => if heights j = i.val then 1 else 0).sum =
        freq i.val := by decide +kernel
    rw [← Fin.sum_ofFn]
    exact table ⟨a,h⟩
  have e (i) : heights i ≠ a := by have := heights_bound i; omega
  simp only [e,↓reduceIte,sum_const_zero]
  unfold freq
  split_ifs <;> omega

theorem step_phase (j : Bool × Fin 120) :
    E₈.phase k (O) (E₈.dynkinCoordinates.symm (step j)) = v k ^ SignedHeight.value heights j := by
  rcases j with ⟨s,j⟩
  cases s
  · change E₈.phase k (O) (E₈.dynkinCoordinates.symm (-eps j)) = v k ^ (-(heights j : ℤ))
    rw [point_neg,zpow_neg,← heights_eq,← letter_eq]
    exact map_inv (weightExponential E₈.levelForm.form (E₈.shiftedLevel k)
      (E₈.shiftWeight 0)) (Multiplicative.ofAdd (E₈.dynkinCoordinates.symm (eps j)))
  change letter k 0 j = v k ^ (heights j : ℤ)
  rw [letter_eq,heights_eq]

def mult (m a : ℕ) := freq a + freq (m-a)

theorem mult_eq {a : ℕ} (ha : a < (N)) : SignedHeight.count heights (N) a = mult (N) a := by
  rw [SignedHeight.count_eq _ ha (by
    intro j; have := heights_bound j; change _ ∧ _ < k+30; omega),freq_eq,freq_eq]
  rfl

def Preserves (m e : ℕ) := ∀ a : ℕ, a < m → mult m a ≤ mult m (e*a%m)

theorem preserves (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ (v k) = v k ^ e)
    (fix : ∀ a : Weight E₈ k, σ (a.qdim : ℂ) = a.qdim) :
    Preserves (N) e := by
  intro a ha
  rw [← mult_eq ha,← mult_eq (Nat.mod_lt _ (E₈.shiftedLevel_pos k))]
  exact SignedHeight.stable heights form (O) step step_injective onLattice_step (v_primitive k)
    (v_ne_zero k) step_phase σ g (by intro i; rw [character_qdim,fix]) a

end CatLib.WZW.TypeE8
