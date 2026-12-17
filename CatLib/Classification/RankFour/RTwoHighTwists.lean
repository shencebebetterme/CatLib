/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:18:32 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # The two exceptional central twists for the quadratic table with n = 2 -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RTwo
open scoped ComplexConjugate

private theorem twist_data {z : ℂ} (hz : IsOfFinOrder z) :
    IsIntegral ℤ z ∧ IsIntegral ℤ (conj z) ∧ z*conj z=1 := by
  obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  have cn : (conj z)^n=1 := by rw [←map_pow,pow,map_one]
  refine ⟨IsIntegral.of_pow hn (pow ▸ isIntegral_one),IsIntegral.of_pow hn (cn ▸ isIntegral_one),?_⟩
  rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one pow hn.ne']
  norm_num

private theorem gram_divisibility {α β T : ℝ} {z v : ℂ} (hz : IsOfFinOrder z)
    (hv : IsOfFinOrder v) (sum : α+β=2*T)
    (phase : (α:ℂ)*z+β*v= -(T:ℂ)) {k : ℤ} {c : ℝ} (cp : c≠0)
    (prod : α*β=k*c) (sq : T^2=40*c) (kn : k≠0) : k∣120 := by
  obtain ⟨iz,cz,zu⟩ := twist_data hz
  obtain ⟨iv,cv,vu⟩ := twist_data hv
  let J := z*conj v+v*conj z
  have int : IsIntegral ℤ J := (iz.mul cv).add (iv.mul cz)
  have conjugated := congrArg (starRingEnd ℂ) phase
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal] at conjugated
  have norm : ((α:ℂ)*z+β*v)*((α:ℂ)*conj z+β*conj v)=(T:ℂ)^2 := by
    rw [phase,conjugated]; ring
  have eq : (α:ℂ)*(β:ℂ)*(2-J)=3*(T:ℂ)^2 := by
    dsimp [J]
    have total : (α:ℂ)+(β:ℂ)=2*(T:ℂ) := by exact_mod_cast sum
    linear_combination (congrArg (·^2) total) - norm + (α:ℂ)^2*zu + (β:ℂ)^2*vu
  have prod' : (α:ℂ)*(β:ℂ)=(k:ℂ)*(c:ℂ) := by exact_mod_cast prod
  have sq' : (T:ℂ)^2=40*(c:ℂ) := by exact_mod_cast sq
  have kc : (k:ℂ)≠0 := by exact_mod_cast kn
  rw [prod',sq'] at eq
  have value : (2-J)=(120:ℚ)/k := by
    push_cast
    apply (eq_div_iff kc).mpr
    apply mul_right_cancel₀ (by exact_mod_cast cp : (c:ℂ)≠0)
    linear_combination eq
  have i : IsIntegral ℤ (2-J) := (isIntegral_natCast 2).sub int
  have rat : IsIntegral ℤ ((120:ℚ)/k) := (isIntegral_ratCast_iff (K:=ℂ)).mp (by
    rw [Rat.cast_div,Rat.cast_intCast];exact value ▸ i)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (n:ℚ)=120/k at hn
  have eqn := (eq_div_iff (by exact_mod_cast kn : (k:ℚ)≠0)).mp hn
  exact ⟨n,by rw [mul_comm]; exact_mod_cast eqn.symm⟩

/-- The Gram and first-indicator equations force the two exceptional rows
to have b = 2 and u = 1. Their twists and squared twists both sum to -1. -/
theorem high_twists (δ : ℝ) (positive : 0<δ) (square : δ^2=6*δ+1)
    (b₁ b₂ : ℕ) (s₁ s₂ : ℤ) (z₁ z₂ : ℂ)
    (sign₁ : s₁=1 ∨ s₁= -1) (sign₂ : s₂=1 ∨ s₂= -1)
    (bpos₁ : 1≤b₁) (bpos₂ : 1≤b₂) (bound : b₁^2+b₂^2≤26)
    (weight : s₁*b₁+s₂*b₂=4)
    (hz₁ : IsOfFinOrder z₁) (hz₂ : IsOfFinOrder z₂)
    (phase : (s₁:ℂ)*(3*b₁*(δ:ℂ)+2*s₁)*z₁+
      (s₂:ℂ)*(3*b₂*(δ:ℂ)+2*s₂)*z₂= -(6*(δ:ℂ)+2)) :
    s₁=1 ∧ s₂=1 ∧ b₁=2 ∧ b₂=2 ∧ z₁+z₂= -1 ∧ z₁^2+z₂^2= -1 := by
  let k : ℤ := 9*(s₁*b₁)*(s₂*b₂)+4
  let A : ℝ := s₁*(3*b₁*δ+2*s₁)
  let B : ℝ := s₂*(3*b₂*δ+2*s₂)
  let T := 6*δ+2
  have s₁sq : (s₁:ℝ)^2=1 := by rcases sign₁ with h|h <;> rw [h] <;> norm_num
  have s₂sq : (s₂:ℝ)^2=1 := by rcases sign₂ with h|h <;> rw [h] <;> norm_num
  have wt : (s₁:ℝ)*b₁+s₂*b₂=4 := by exact_mod_cast weight
  have repA : A=3*((s₁:ℝ)*b₁)*δ+2 := by dsimp [A];linear_combination 2*s₁sq
  have repB : B=3*((s₂:ℝ)*b₂)*δ+2 := by dsimp [B];linear_combination 2*s₂sq
  have kn : k≠0 := by
    rw [show k=9*((s₁*b₁)*(s₂*b₂))+4 by dsimp [k];ring]
    omega
  have div : k∣120 := by
    apply gram_divisibility (α:=A) (β:=B) (T:=T) hz₁ hz₂
    · rw [repA,repB];dsimp [T];linear_combination 3*δ*wt
    · simpa [A,B,T] using phase
    · exact (sq_pos_of_pos positive).ne'
    · rw [repA,repB]
      dsimp [k];push_cast
      linear_combination 6*δ*wt - 4*square
    · dsimp [T];linear_combination -4*square
    · exact kn
  have b₁le : b₁≤5 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith only [bound,le,Nat.zero_le (b₂^2)]
  have b₂le : b₂≤5 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith only [bound,le,Nat.zero_le (b₁^2)]
  have chosen : s₁=1 ∧ s₂=1 ∧ b₁=2 ∧ b₂=2 := by
    dsimp only [k] at div
    rcases sign₁ with rfl|rfl <;> rcases sign₂ with rfl|rfl <;>
      interval_cases b₁ <;> interval_cases b₂ <;>
      first | decide | contradiction
  obtain ⟨rfl,rfl,rfl,rfl⟩ := chosen
  have tn : (6*(δ:ℂ)+2)≠0 := by exact_mod_cast (show (6*δ+2)≠0 by positivity)
  have s : z₁+z₂= -1 := by
    apply mul_left_cancel₀ tn
    push_cast at phase
    linear_combination phase
  have c := congrArg (starRingEnd ℂ) s
  simp only [map_add,map_neg,map_one] at c
  have zu := (twist_data hz₁).2.2
  have vu := (twist_data hz₂).2.2
  have prod : z₁*z₂=1 := by linear_combination z₁*z₂*c - z₂*zu - z₁*vu - s
  exact ⟨rfl,rfl,rfl,rfl,s,by linear_combination (congrArg (·^2) s)-2*prod⟩

end CatLib.RankFour.RTwo
