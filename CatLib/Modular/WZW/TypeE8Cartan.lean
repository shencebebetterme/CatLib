/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:50:12 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Graph

/-! # The eight zero-weight vectors in the E₈ adjoint

On the zero space, the raising maps have diagonal entry [2] and
off-diagonal entries given by the Dynkin graph. The last cofactor
column detects the last coordinate of any kernel vector and provides
a correction vector for the E₈ tensor square.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def coefficient (d : ℂ) (i j : Fin 8) : ℂ :=
  if i = j then d else if CartanMatrix.E 8 i j = -1 then 1 else 0

def output (d : ℂ) (u : Fin 8 → ℂ) (i : Fin 8) := ∑ j, coefficient d i j * u j

theorem output_eq (d : ℂ) (u : Fin 8 → ℂ) :
    output d u = ![d*u 0 + u 2,d*u 1 + u 3,d*u 2 + u 0 + u 3,
      d*u 3 + u 1 + u 2 + u 4,d*u 4 + u 3 + u 5,d*u 5 + u 4 + u 6,
      d*u 6 + u 5 + u 7,d*u 7 + u 6] := by
  ext i
  fin_cases i <;> norm_num [output,coefficient,CartanMatrix.E,Fin.sum_univ_succ] <;> ring

def determinant (d : ℂ) : ℂ := d^8 - 7*d^6 + 14*d^4 - 8*d^2 + 1

def cofactor (d : ℂ) : Fin 8 → ℂ :=
  ![d,1-d^2,-d^2,d^3-d,-d^4+3*d^2-1,d^5-4*d^3+2*d,
    -d^6+5*d^4-5*d^2+1,d^7-6*d^5+9*d^3-3*d]

theorem output_cofactor (d : ℂ) (i : Fin 8) :
    output d (cofactor d) i = if i = 7 then determinant d else 0 := by
  rw [output_eq]
  fin_cases i <;> norm_num [cofactor,determinant] <;> ring

theorem output_zero (d : ℂ) (hd : d ≠ 0) (hdet : determinant d ≠ 0)
    (u : Fin 8 → ℂ) (h : ∀ i, output d u i = 0) : u = 0 := by
  have e : determinant d * u 7 = 0 := by
    have eq : ∑ i, cofactor d i * output d u i = determinant d * u 7 := by
      rw [output_eq]
      norm_num [cofactor,determinant,Fin.sum_univ_succ]
      ring
    rw [← eq]
    simp [h]
  have h₇ := (mul_eq_zero.mp e).resolve_left hdet
  simp only [output_eq] at h
  have h₆ : u 6 = 0 := by simpa [h₇] using h 7
  have h₅ : u 5 = 0 := by simpa [h₇,h₆] using h 6
  have h₄ : u 4 = 0 := by simpa [h₆,h₅] using h 5
  have h₃ : u 3 = 0 := by simpa [h₅,h₄] using h 4
  have h₁ : u 1 = 0 := by simpa [h₃,hd] using h 1
  have h₂ : u 2 = 0 := by simpa [h₄,h₃,h₁] using h 3
  have h₀ : u 0 = 0 := by simpa [h₃,h₂] using h 2
  ext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "X" => E8Adjoint.adjoint k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

theorem param_eq (i : Fin 8) : (D).param i = E₈.q k := by
  change E₈.q k ^ 1 = _
  exact pow_one _

theorem two_eq : (δ) = (E₈.q k : ℂ) + (E₈.q k : ℂ)⁻¹ := by
  have h₁ := quantumInteger_one (D) graph.short
  unfold ShortGraph.two
  rw [show (2 : ℤ) = 1+1 by decide,quantumInteger_add,h₁,mul_one,mul_one,param_eq]
  simp [weight,add_comm]

private theorem factor (q : ℂ) (hq : q ≠ 0) :
    determinant (q + q⁻¹) * q^8 * (q^14-q^12+q^10+q^4-q^2+1) * (q^30-1) =
      (q^2)^30 - 1 := by
  unfold determinant
  field_simp
  ring

theorem determinant_ne (hk : 1 ≤ k) : determinant (δ) ≠ 0 := by
  intro h
  rw [two_eq] at h
  have e := factor _ (E₈.q k).ne_zero
  rw [h,zero_mul,zero_mul,zero_mul,eq_comm,sub_eq_zero] at e
  have hd := Nat.le_of_dvd (by decide : 0 < 30) (orderOf_dvd_of_pow_eq_one e)
  rw [orderOf_q_sq,dualCoxeter_E₈,show E₈.lacing = 1 from rfl,one_mul] at hd
  omega

def zeroVector (u : Fin 8 → ℂ) : (X).obj.V :=
  ∑ i, u i • (B) (zeroVertex i)

private theorem arrow_zero : ∀ i j, arrow .pos i (zeroVertex j) =
    if i = j then some (simple i,1)
    else if CartanMatrix.E 8 i j = -1 then some (simple i,0) else none := by decide +kernel

theorem zero_raise (u : Fin 8 → ℂ) (i : Fin 8) :
    (X).obj.ρ (dp (D) .pos i 1) (zeroVector k u) = output (δ) u i • (B) (simple i) := by
  rw [zeroVector,output,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  have e := arrow_zero i j
  rw [map_smul,coefficient]
  split_ifs at e ⊢
  · rw [graph_action k e,pow_one,smul_smul,mul_comm]
  · rw [graph_action k e,pow_zero,one_smul,one_mul]
  rw [graph_kill k e,smul_zero,zero_mul,zero_smul]

end CatLib.WZW.TypeE8
