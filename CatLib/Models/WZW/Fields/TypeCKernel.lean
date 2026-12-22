/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:14:55 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCPoint

/-! # Signed permutation of the symplectic alphabet from the global field -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The first r positive and negative powers of w. -/
def Near (w : ℂ) (r : ℕ) (x : ℂ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i ≤ r ∧ (x = w^i ∨ x = (w^i)⁻¹)

end CatLib.WZW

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


theorem kernel_roots (b : Fin n → ℕ) {x : ℂ} (hx : x ≠ 0) :
    kernel hn k b (-x⁻¹) = 0 ↔
      ∃ j, x = letter hn k b j ∨ x = (letter hn k b j)⁻¹ := by
  have h (y : ℂ) : 1 + -x⁻¹*y = 0 ↔ x = y := by
    rw [neg_mul,← sub_eq_add_neg,sub_eq_zero,eq_inv_mul_iff_mul_eq₀ hx,mul_one]
  simp only [kernel,prod_eq_zero_iff,mem_univ,true_and,mul_eq_zero,h]

theorem kernel_at_vacuum {x : ℂ} (hx : x ≠ 0) :
    kernel hn k 0 (-x⁻¹) = 0 ↔ Near (v hn k) n x := by
  rw [kernel_roots hn _ hx]
  have e (i : Fin n) : letter hn k 0 i = v hn k ^ (n-i.val) := by
    rw [letter_eq,position_eq]
    simp
  constructor
  · rintro ⟨j,h⟩
    rw [e] at h
    exact ⟨_,by omega,by omega,h⟩
  · rintro ⟨i,lo,hi,h⟩
    refine ⟨⟨n-i,by omega⟩,?_⟩
    rw [e,show n-(⟨n-i,by omega⟩ : Fin n).val = i by dsimp; omega]
    exact h

include hk in
theorem kernel_action (σ : ℂ ≃+* ℂ) {s : ℂ} (hs : s*s=1)
    (ha : ∀ a : Weight (T) k, σ a.qdim = signAt s (parity n a.degree) * (a.qdim : ℂ))
    {x : ℂ} (hx : x ≠ 0) :
    Near (v hn k) n x ↔ Near (v hn k) n (s * σ x) := by
  obtain ⟨b,hb⟩ := letter_point hn (k := k) σ hs
  have eq (z : ℂ) : kernel hn k b z = kernel hn k 0 z := by
    let S : Submodule ℂ ((Fin n → ℕ) → ℂ) := {
      carrier := {f | f b = f 0}
      zero_mem' := rfl
      add_mem' := fun {f g} hf hg => congrArg₂ (· + ·) hf hg
      smul_mem' := fun r {f} hf => congrArg (r • ·) hf }
    have le : (T).probeSpace k ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,rfl⟩
      change (T).probeValue k a.integrableModule b = (T).probeValue k a.integrableModule 0
      rw [probe_point hn σ hs b hb,ha,← mul_assoc,
        show signAt s (parity n a.degree) * signAt s (parity n a.degree) = 1 by
          unfold signAt; split <;> simp [hs],one_mul]
      exact ((T).probeValue_integrable k a (Weight.vacuum (T) k) |>.trans
        ((a.actualCharacter_eq _ ((T).characters a)).trans ((T).character_qdim k a))).symm
    exact le (kernel_probe hn hk z)
  have ns : s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have nz := mul_ne_zero ns ((map_ne_zero_iff σ σ.injective).mpr hx)
  rw [← kernel_at_vacuum hn hx,← kernel_at_vacuum hn nz,← eq (-(s * σ x)⁻¹),
    kernel_roots hn _ hx,kernel_roots hn _ nz]
  apply exists_congr
  intro j
  rw [hb,mul_inv_rev,inv_eq_of_mul_eq_one_right hs,mul_comm _ s,← map_inv₀,
    mul_right_inj' ns,mul_right_inj' ns,σ.injective.eq_iff,σ.injective.eq_iff]

end CatLib.WZW.TypeC
