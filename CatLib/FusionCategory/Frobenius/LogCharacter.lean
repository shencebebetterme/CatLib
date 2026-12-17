/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:20:48 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Additive characters of the nonzero complex numbers detect nontorsion

The complex logarithm becomes additive modulo the rational span of its
period. Rational linear functionals on the quotient separate points.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Complex Real
set_option backward.isDefEq.respectTransparency false

structure LogCharacter where
  val : ℂ → ℂ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y

namespace LogCharacter

theorem one (L : LogCharacter) : L.val 1 = 0 := by
  have h := L.mul one_ne_zero one_ne_zero
  rwa [one_mul,eq_comm,add_eq_left] at h

theorem pow (L : LogCharacter) {z : ℂ} (nz : z ≠ 0) (n : ℕ) : L.val (z^n) = n • L.val z := by
  induction n with
  | zero => rw [pow_zero,L.one,zero_smul]
  | succ n ih => rw [pow_succ,L.mul (pow_ne_zero _ nz) nz,ih,add_smul,one_smul]

theorem torsion (L : LogCharacter) {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) :
    L.val z = 0 := by
  have nz : z ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact zero_ne_one h
  have e := L.pow nz n
  rw [h,L.one,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hn.ne')

theorem detects {z : ℂ} (nz : z ≠ 0) (all : ∀ L : LogCharacter, L.val z = 0) :
    ∃ n : ℕ, 0 < n ∧ z^n = 1 := by
  let t : ℂ := 2 * π * I
  let W := Submodule.span ℚ {t}
  have mem : Complex.log z ∈ W := by
    by_contra bad
    obtain ⟨f,hf,hw⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
    have kill (k : ℤ) : f ((k : ℂ) * t) = 0 := by
      have h : f ((k : ℂ) * t) ∈ W.map f :=
        ⟨_,Submodule.mem_span_singleton.mpr ⟨(k : ℚ),by simp [Algebra.smul_def]⟩,rfl⟩
      rwa [hw,Submodule.mem_bot] at h
    let L : LogCharacter := {
      val a := (f (Complex.log a) : ℂ)
      mul := by
        intro x y hx hy
        obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
          (show Complex.exp (Complex.log (x*y)) = Complex.exp (Complex.log x + Complex.log y) by
            rw [Complex.exp_log (mul_ne_zero hx hy),Complex.exp_add,Complex.exp_log hx,Complex.exp_log hy])
        rw [hk,map_add,kill,map_add,add_zero,Rat.cast_add] }
    exact hf (Rat.cast_eq_zero.mp (all L))
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨q.den,q.den_pos,?_⟩
  have h : (q.den : ℂ) * Complex.log z = (q.num : ℂ) * t := by
    rw [← hq,Algebra.smul_def,← mul_assoc]
    congr 1
    change (q.den : ℂ) * (q : ℂ) = _
    rw [mul_comm,Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  have a := congrArg Complex.exp h
  rw [Complex.exp_nat_mul,Complex.exp_log nz] at a
  exact a.trans (Complex.exp_int_mul_two_pi_mul_I _)

end LogCharacter
end CatLib.Frobenius.External
