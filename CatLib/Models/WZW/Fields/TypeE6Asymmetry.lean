/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:21:15 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE6Probes
public import CatLib.Models.WZW.Fields.Inversion

/-! # An asymmetric product of E₆ characters

Multiplying the values at two fundamental labels removes the cube root.
The resulting Laurent polynomial distinguishes the primitive root from
its inverse at all heights greater than fourteen.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₆.shiftedLevel k
local notation "X" => vector hk true
local notation "Q" => zeta (E₆.shiftedLevel k)

set_option maxHeartbeats 4000000 in
theorem difference (q : ℂ) (h : q ≠ 0) :
    q * (firstPoly q * thirdPoly q - q^36 * (firstPoly q⁻¹ * thirdPoly q⁻¹)) =
      (q^14-1)*(q^10-1)*(q^8-1)*(q^4-1)*(q^2-1) := by
  unfold firstPoly thirdPoly
  field_simp
  ring

theorem asymmetric (hk' : 3 ≤ k) :
    firstPoly (Q) * thirdPoly (Q) ≠ (Q)^36 * (firstPoly (Q)⁻¹ * thirdPoly (Q)⁻¹) := by
  have h : κ = k+12 := rfl
  have q : IsPrimitiveRoot (Q) κ := Complex.isPrimitiveRoot_exp _ (E₆.shiftedLevel_pos k).ne'
  have f (a : ℕ) (lo : 0 < a) (hi : a ≤ 14) : (Q)^a - 1 ≠ 0 :=
    sub_ne_zero.mpr (q.pow_ne_one_of_pos_of_lt lo.ne' (by omega))
  intro g
  have e := difference (Q) (Complex.exp_ne_zero _)
  rw [← g,sub_self,mul_zero] at e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (f 14 (by decide) (by decide))
    (f 10 (by decide) (by decide))) (f 8 (by decide) (by decide))) (f 4 (by decide) (by decide)))
    (f 2 (by decide) (by decide))) e.symm

theorem product_identity :
    (probe hk ![1,0,0,0,0,0] * probe hk ![0,0,1,0,0,0]) * (Q)^18 =
      firstPoly (Q) * thirdPoly (Q) := by
  rw [← first_probe hk,← third_probe hk,← cube]
  ring

theorem probe_fix (hk' : 3 ≤ k) (σ : ℂ ≃+* ℂ)
    (fix : ∀ x ∈ eigenvalueField E₆ k, σ x = x)
    (g : σ (Q) = (Q) ∨ σ (Q) = (Q)⁻¹) :
    σ (v k) = v k := by
  have l : 1 ≤ k := by omega
  have f : σ (probe l ![1,0,0,0,0,0]) = probe l ![1,0,0,0,0,0] :=
    fix _ (probe_mem (vector l true)
      (⟨![1,0,0,0,0,0],by rw [level_eq]; exact l⟩ : Weight E₆ k))
  have t : σ (probe l ![0,0,1,0,0,0]) = probe l ![0,0,1,0,0,0] :=
    fix _ (probe_mem (vector l true)
      (⟨![0,0,1,0,0,0],by rw [level_eq]; exact (show 2 ≤ k by omega)⟩ : Weight E₆ k))
  have p := product_identity l
  have eq : σ (Q) = (Q) := by
    rcases g with g|g
    · exact g
    exfalso
    apply asymmetric hk'
    have a := congrArg σ p
    simp only [map_mul,map_add,map_pow,map_one,map_ofNat,firstPoly,thirdPoly,f,t,g] at a
    rw [← p,← show _ = firstPoly (Q)⁻¹ * thirdPoly (Q)⁻¹ from a,inv_pow]
    have nz : (Q) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have nz : probe l ![1,0,0,0,0,0] ≠ 0 := by
    intro he
    apply asymmetric hk'
    rw [he,zero_mul,zero_mul] at p
    have a := congrArg (starRingAut : ℂ ≃+* ℂ) p
    have c : (starRingAut : ℂ ≃+* ℂ) (Q) = (Q)⁻¹ := zeta_conjugate _
    simp only [firstPoly,thirdPoly,map_zero,map_mul,map_add,map_pow,map_one,map_ofNat,c] at a
    rw [← p,← show 0 = firstPoly (Q)⁻¹ * thirdPoly (Q)⁻¹ from a,mul_zero]
  have r : probe l ![1,0,0,0,0,0] * (Q)^9 = firstPoly (Q) * v k := by
    rw [← first_probe l,← cube]
    ring
  have u := congrArg σ r
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat,firstPoly,eq,f] at u
  have n : firstPoly (Q) ≠ 0 := by
    rw [← first_probe l]
    exact mul_ne_zero nz (pow_ne_zero _ (v_ne_zero k))
  exact mul_left_cancel₀ n (u.symm.trans r)

end CatLib.WZW.TypeE6
