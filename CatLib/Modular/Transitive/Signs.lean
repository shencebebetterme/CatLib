/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:31:59 +08:00
-/
module

public import CatLib.Modular.Transitive.SineCharacter

/-! # Recovering a based table from a character up to signs -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open SlTwo
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I]

/-- A character whose values are independent over the integers determines
the based multiplication table even if only the squared values are known. -/
theorem recover (a b : I → I → I → ℕ) (d q : I → ℂ)
    (hd : ∀ i j, d i * d j = ∑ k, (a i j k : ℂ)*d k)
    (hq : ∀ i j, q i * q j = ∑ k, (b i j k : ℂ)*q k)
    (sq : ∀ i, q i ^ 2 = d i ^ 2) (lin : LinearIndependent ℤ d) :
    a = b ∧ ∃ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, q i = s i • d i) ∧
      ∀ i j k, b i j k ≠ 0 → s k = s i * s j := by
  have ex (i : I) : ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ q i = z • d i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq i) with e|e
    · exact ⟨1,.inl rfl,by simp [e]⟩
    · exact ⟨-1,.inr rfl,by simp [e]⟩
  choose s sign val using ex
  have coeff (i j k : I) : s i * s j * a i j k = s k * b i j k := by
    have e : ∑ l, (s i * s j * (a i j l:ℤ) - s l * (b i j l:ℤ)) • d l = 0 := by
      have step (l : I) : (s i * s j * (a i j l:ℤ) - s l * (b i j l:ℤ)) • d l =
          ((s i:ℂ)*s j)*((a i j l:ℂ)*d l) - (b i j l:ℂ)*q l := by
        rw [val l]
        simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
        ring
      simp_rw [step]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← hd,← hq,val i,val j,
        zsmul_eq_mul,zsmul_eq_mul]
      ring
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp lin _ e k)
  have eq : a = b := by
    funext i j k
    have e := congrArg Int.natAbs (coeff i j k)
    have unit (l : I) : (s l).natAbs = 1 := by rcases sign l with h|h <;> simp [h]
    simpa only [Int.natAbs_mul,unit,Int.natAbs_natCast,one_mul] using e
  refine ⟨eq,s,sign,val,fun i j k ne => ?_⟩
  have e := coeff i j k
  rw [eq] at e
  exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr ne) e.symm

theorem even_sign {k : ℕ} (hk : 3 ≤ k) (s : Fin (k/2+1) → ℤ)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (mul : ∀ i j l, evenTable k i j l ≠ 0 → s l = s i * s j) :
    ∀ i, s i = 1 := by
  let r : Fin (k/2+1) := ⟨1,by omega⟩
  have step (i j : Fin (k/2+1)) (e : j.val = i.val+1) : evenTable k r i j ≠ 0 := by
    change fusionCoeff k 2 (2*i.val) (2*j.val) ≠ 0
    simp only [fusionCoeff,Nat.even_iff]
    split <;> omega
  have sr : s r = 1 := by
    have eq := mul r r r (by
      change fusionCoeff k 2 2 2 ≠ 0
      have h : 2+2+2 ≤ 2*k := by omega
      norm_num [fusionCoeff,Nat.even_iff,show 6 ≤ 2*k from h])
    rcases sign r with h|h
    · exact h
    · norm_num [h] at eq
  intro i
  induction i using Fin.induction with
  | zero =>
    have e := mul r 0 r (step 0 r rfl)
    rwa [sr,one_mul,eq_comm] at e
  | succ i ih =>
    rw [mul r i.castSucc i.succ (step _ _ rfl),sr,ih,one_mul]

end CatLib.Transitive
