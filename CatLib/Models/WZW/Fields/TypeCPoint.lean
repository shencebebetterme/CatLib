/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:14:05 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCSign

/-! # Evaluation at scaled and translated points of the symplectic torus -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1

local notation "L" => Fin n → ℤ

theorem half_period : v hn k ^ κ = -1 := by
  have h := v_primitive hn k
  have p := (T).shiftedLevel_pos k
  have e : (v hn k ^ κ)^2 = 1^2 := by
    rw [← pow_mul,Nat.mul_comm,h.pow_eq_one,one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (h.pow_ne_one_of_pos_of_lt p.ne' (by omega))

theorem letter_point (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1) :
    ∃ b : Fin n → ℕ, ∀ j, letter hn k b j = s * σ (letter hn k 0 j) := by
  let w := v hn k
  have p := (T).shiftedLevel_pos k
  let : NeZero (2*κ) := ⟨by omega⟩
  obtain ⟨d,_,hd⟩ := (v_primitive hn k).eq_pow_of_pow_eq_one
    (show σ w ^ (2*κ) = 1 by rw [← map_pow,(v_primitive hn k).pow_eq_one,map_one])
  have dp : d ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hd
    exact v_ne_one hn k (σ.injective (hd.symm.trans (map_one σ).symm))
  obtain ⟨e,he⟩ : ∃ e : ℕ, v hn k ^ e = s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2 = 1^2 by simpa [sq] using hs) with h|h
    · exact ⟨0,(pow_zero _).trans h.symm⟩
    · exact ⟨κ,(half_period hn).trans h.symm⟩
  let z : Fin n := ⟨n-1,by omega⟩
  let b (i : Fin n) := (d-1) + if i=z then e else 0
  refine ⟨b,fun j => ?_⟩
  have hj : j ≤ z := by simp [Fin.le_def,z]; omega
  have eq : position b j = e + d*position 0 j := by
    have h : ∀ i, b i+1 = d + if i=z then e else 0 := by
      intro i; unfold b; split <;> omega
    simp only [position,h,sum_add_distrib,sum_const,sum_ite_eq',mem_filter,mem_univ,true_and,
      hj,ite_true,Pi.zero_apply,zero_add,smul_eq_mul,mul_one]
    ring
  rw [letter_eq,letter_eq,eq,pow_add,pow_mul,he,hd,map_pow]

theorem signAt_inv {s : ℂ} (hs : s*s=1) (p : ZMod 2) :
    (signAt s p)⁻¹ = signAt s (-p) := by
  have h := signAt_add hs p (-p)
  rw [add_neg_cancel,show signAt s 0 = 1 by simp [signAt]] at h
  exact inv_eq_of_mul_eq_one_right h.symm

theorem probe_point (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1) (b : Fin n → ℕ)
    (hb : ∀ j, letter hn k b j = s * σ (letter hn k 0 j)) (a : Weight (T) k) :
    (T).probeValue k a.integrableModule b =
      signAt s (parity n a.degree) * σ a.qdim := by
  have value_eq (x : L) :
      value hn k b x = signAt s (parity n x) * σ (value hn k 0 x) := by
    refine eps_induction (fun x => value hn k b x = signAt s (parity n x) *
      σ (value hn k 0 x)) ?_ ?_ ?_ ?_ x
    · simp [value_zero,signAt]
    · intro x y hx hy
      rw [value_add,value_add,hx,hy,map_mul,map_add,signAt_add hs]
      ring
    · intro x hx
      rw [value_neg,value_neg,hx,map_neg,map_inv₀,mul_inv_rev,signAt_inv hs,mul_comm]
    · intro j
      rw [parity_eps hn (k := 1) le_rfl,show signAt s 1 = s by simp [signAt]]
      exact hb j
  have h : (T).probeValue k a.integrableModule 0 = (a.qdim : ℂ) := by
    rw [show (0 : Fin n → ℕ) = (Weight.vacuum (T) k).val from rfl, probeValue_integrable,
      a.actualCharacter_eq _ ((T).characters a),character_qdim]
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  rw [← h,probeValue_eq,probeValue_eq,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have e := value_eq (a.alcoveModule.p.degree i)
  rw [Weight.basis_grading (t := T) (parity n) (parity_cartan hn) a i] at e
  exact e

end CatLib.WZW.TypeC
