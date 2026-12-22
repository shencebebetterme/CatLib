/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:42:00 +08:00
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-! # The real part of the quadratic Gauss sum at odd modulus

The average of the four powers of the normalized Fourier matrix is a
projector. Its rank determines whether the trace is real or imaginary.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticPhase
open AddChar Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero n]

open Matrix

omit [NeZero n] in
theorem odd_unit (h : Odd n) : IsUnit (2 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr h)

abbrev Char (n : ℕ) := AddChar (ZMod n) ℂ

def gauss (ψ : Char n) : ℂ := ∑ a, ψ (a^2)

theorem odd_norm {ψ : Char n} (h : Odd n) (p : ψ.IsPrimitive) :
    gauss ψ * conj (gauss ψ) = n := by
  let g : ZMod n × ZMod n → ZMod n × ZMod n := fun a => (a.1+a.2,a.1-a.2)
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have e1 : a+b = c+d := congrArg Prod.fst e
    have e2 : a-b = c-d := congrArg Prod.snd e
    exact Prod.ext ((odd_unit h).mul_right_inj.mp (show 2*a = 2*c by linear_combination e1+e2))
      ((odd_unit h).mul_right_inj.mp (show 2*b = 2*d by linear_combination e1-e2))
  let e := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  rw [gauss,map_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type']
  calc
    _ = ∑ z : ZMod n × ZMod n, ψ (z.1*z.2) := by
      apply Fintype.sum_equiv e
      rintro ⟨a,b⟩
      change ψ (a^2) * conj (ψ (b^2)) = ψ ((a+b)*(a-b))
      rw [← map_neg_eq_conj,← map_add_eq_mul]
      congr 1
      ring
    _ = (n:ℂ) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp_rw [sum_mulShift _ p]
      simp

section Rank
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem rank (A : Matrix ι ι ℂ) (h : A^4 = 1) :
    ∃ m : ℕ, (4:ℂ)*m = Fintype.card ι + trace A + trace (A^2) + trace (A^3) := by
  let B := 1 + A + A^2 + A^3
  have hb : B * B = (4:ℂ) • B := by
    have v : B * A = B := by
      unfold B
      rw [add_mul,add_mul,add_mul,one_mul,← sq,← pow_succ,← pow_succ,h]
      abel
    conv_lhs => rhs; unfold B
    rw [mul_add,mul_add,mul_add,mul_one,v,show A^2 = A*A from sq _,← mul_assoc,v,v,
      show A^3 = A*A*A by noncomm_ring,← mul_assoc,← mul_assoc,v,v,v]
    rw [show (4:ℂ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
  let E := (4:ℂ)⁻¹ • B
  have idem : IsIdempotentElem (toLin' E) := by
    change (toLin' E).comp (toLin' E) = _
    rw [← toLin'_mul]
    unfold E
    rw [smul_mul_assoc,mul_smul_comm,hb,inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0)]
  refine ⟨Module.finrank ℂ (LinearMap.range (toLin' E)),?_⟩
  have t := (LinearMap.IsIdempotentElem.isProj_range _ idem).trace
  rw [trace_toLin'_eq] at t
  rw [← t]
  simp only [E,B,trace_smul,smul_eq_mul,trace_add,trace_one]
  ring

end Rank

theorem odd_trace {ψ : Char n} (h : Odd n) (p : ψ.IsPrimitive) {c : ℂ}
    (rc : conj c = c) (sqc : c*c*n = 1) :
    ∃ m : ℕ, (4:ℂ)*m = n + c * gauss ψ + 1 + conj (c * gauss ψ) := by
  let F : Matrix (ZMod n) (ZMod n) ℂ := of fun i j => c * ψ (i*j)
  have sqF (i j : ZMod n) : (F^2) i j = if j = -i then 1 else 0 := by
    rw [sq,Matrix.mul_apply]
    calc
      _ = c*c * ∑ x, ψ (x * (j+i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [F,of_apply,mul_add,map_add_eq_mul]
        rw [mul_comm i x]
        ring
      _ = _ := by rw [sum_mulShift _ p,ZMod.card]; simp only [eq_neg_iff_add_eq_zero]; split <;> simp [sqc]
  have left (i j : ZMod n) (A : Matrix (ZMod n) (ZMod n) ℂ) :
      (F^2 * A) i j = A (-i) j := by
    simp [Matrix.mul_apply,sqF]
  have fourth : F^4 = 1 := by
    rw [show 4=2+2 from rfl,pow_add]
    ext i j
    rw [left,sqF,neg_neg,Matrix.one_apply]; simp only [eq_comm]
  obtain ⟨m,e⟩ := rank F fourth
  have tr : trace F = c * gauss ψ := by simp [trace,F,gauss,Finset.mul_sum,sq]
  have inv (i : ZMod n) : i = -i ↔ i = 0 := by
    rw [eq_neg_iff_add_eq_zero,← two_mul]
    exact ⟨fun e => (odd_unit h).mul_right_inj.mp (by rw [e,mul_zero]),fun e => by rw [e,mul_zero]⟩
  have tr₂ : trace (F^2) = 1 := by simp [trace,sqF,inv]
  have tr₃ : trace (F^3) = conj (c*gauss ψ) := by
    rw [← tr,show F^3 = F^2*F from pow_succ _ _]
    simp only [trace,diag_apply,map_sum,left]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,of_apply,neg_mul,map_neg_eq_conj,map_mul,rc]
  exact ⟨m,by rwa [ZMod.card,tr,tr₂,tr₃] at e⟩

end CatLib.QuadraticPhase
