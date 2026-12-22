/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:02:03 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicRoots

/-! # Determining the lower block of the S-matrix by orthogonality -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Frame
variable (H : Frame r)
local notation "x" => d H.b
local notation "τ" => H.σ

theorem add_q (i j : Fin 3) : H.aut i (H.q j) = H.q (i+j) := by
  have h := H.cycle
  fin_cases i <;> fin_cases j <;> simp [q,aut,Fin.reduceAdd,h]

theorem entry_AB (i j : Fin 3) :
    S (H.A i) (H.B j) = H.phase u i * H.phase H.b j * H.q (i+j) := by
  rw [H.entry_A,B,H.dim_step,map_mul,← H.add_q]
  rcases H.phase_sign H.b j with e|e <;> simp [e,q]

def lower (j : Fin 3) := H.phase H.b j * S H.b (H.B j)

theorem lower_orth (i : Fin 3) : ∑ j, H.q (i+j) * H.lower j = 0 := by
  have ne : H.A i ≠ H.b := H.separated i 0
  have ort := orthogonal H.modular H.dim H.self (H.A i) H.b
  rw [ite_eq_right ne,H.sum] at ort
  have part (j : Fin 3) :
      S (H.A i) (H.A j) * S H.b (H.A j) = H.phase u i * H.q j := by
    rw [sMatrix_swap r H.b,H.entry_AA,H.entry_A]
    unfold q
    linear_combination H.phase u i * H.aut j (d H.b) * H.phase_sq u j
  have rest (j : Fin 3) :
      S (H.A i) (H.B j) * S H.b (H.B j) = H.phase u i * (H.q (i+j) * H.lower j) := by
    rw [H.entry_AB,lower]
    ring
  simp only [part,rest,← Finset.mul_sum,H.q_sum,mul_zero,zero_add] at ort
  exact (mul_eq_zero.mp ort).resolve_left (by
    rcases H.phase_sign u i with e|e <;> simp [e])

private theorem constant {a b c l m n : ℂ} (sm : a+b+c = 0) (sq : a^2+b^2+c^2 = 6)
    (e : a*l+b*m+c*n = 0) (g : b*l+c*m+a*n = 0) (h : c*l+a*m+b*n = 0) :
    m = l ∧ n = l := by
  have p : a*b+b*c+c*a = -3 := by linear_combination (a+b+c)/2*sm - sq/2
  constructor
  · linear_combination ((b-a)*e + (c-b)*g + (a-c)*h - (m-l)*sq + (m-l)*p)/9
  linear_combination ((c-a)*e + (a-b)*g + (b-c)*h - (n-l)*sq + (n-l)*p)/9

theorem lower_constant (j : Fin 3) : H.lower j = S H.b H.b := by
  have sm := H.q_sum
  have sq := H.q_sq
  have e := H.lower_orth 0
  have g := H.lower_orth 1
  have h := H.lower_orth 2
  simp only [Fin.sum_univ_three,Fin.reduceAdd] at sm sq e g h
  obtain ⟨a,b⟩ := constant sm sq e g h
  have z : H.lower 0 = S H.b H.b := one_mul _
  fin_cases j
  · exact z
  · exact a.trans z
  · exact b.trans z

theorem phase_B (j : Fin 3) : H.phase H.b j = 1 := by
  have h := H.lower_constant j
  rw [lower,sMatrix_swap r H.b,H.fp,H.fp,← mul_assoc] at h
  have eq := mul_right_cancel₀ (ribbonSimpleDimension_ne_zero r _) h
  refine (H.phase_sign H.b j).resolve_right fun neg => ?_
  rw [neg,neg_one_mul] at eq
  have : -(f (H.B j)) = f H.b := by exact_mod_cast eq
  linarith [fusionFPDim_rep_pos ℂ (H.B j),fusionFPDim_rep_pos ℂ H.b]

theorem dim_B (j : Fin 3) : d (H.B j) = H.q j := by
  rw [B,H.dim_step,H.phase_B,one_mul]

theorem first_B (j : Fin 3) : S H.b (H.B j) = S H.b H.b := by
  simpa only [lower,H.phase_B,one_mul] using H.lower_constant j

theorem bottom_sign : S H.b H.b = 1 ∨ S H.b H.b = -1 := by
  have ort := orthogonal H.modular H.dim H.self H.b H.b
  rw [ite_eq_left rfl,H.sum] at ort
  have a (j : Fin 3) : S H.b (H.A j) ^ 2 = H.q j ^ 2 := by
    rw [sMatrix_swap,H.entry_A,mul_pow,H.phase_sq,one_mul]
  simp only [← pow_two,a,H.q_sq,H.first_B,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at ort
  apply sq_eq_one_iff.mp
  linear_combination ort / 3

theorem entry_BB (i j : Fin 3) : S (H.B i) (H.B j) = S H.b H.b := by
  rw [show H.B i = H.step H.b i from rfl,H.signed,H.phase_B,one_mul,H.first_B]
  rcases H.bottom_sign with e|e <;> simp [e]

end Frame
end CatLib.SmallGlobal.Cubic
