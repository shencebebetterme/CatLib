/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Gram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Dimensions

/-! # Choosing the positive embedding and locating the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical goldenRatio
set_option maxHeartbeats 1000000
attribute [local instance] centerRigid fusionCategory_center

/-- One of a primitive root and its seventh power induces the positive
real embedding on the Fibonacci subfield. -/
theorem embedding :
    ∃ z : ℂ, IsPrimitiveRoot z 60 ∧ (φ : ℂ) = 1 + z^12 + z^48 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (60 : ℕ))
  have prim : IsPrimitiveRoot z 60 := Complex.isPrimitiveRoot_exp 60 (by decide)
  have ne : z^12 ≠ 1 := fun h =>
    (by decide : ¬60 ∣ 12) ((prim.pow_eq_one_iff_dvd _).mp h)
  have eq : 1 + z^12 + z^24 + z^36 + z^48 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination prim.pow_eq_one
  have prod : ((φ : ℂ) - (1 + z^12 + z^48)) * ((φ : ℂ) - (1 + z^24 + z^36)) = 0 := by
    linear_combination phi_sq + (2 - (φ : ℂ)) * eq + (z^12 + z^24) * prim.pow_eq_one
  rcases mul_eq_zero.mp prod with h | h
  · exact ⟨z,prim,sub_eq_zero.mp h⟩
  have power (n : ℕ) : z^n = z^(n%60) := by
    have g := congrArg (fun i : ℕ => z ^ i) (Nat.mod_add_div n 60)
    simpa only [pow_add,pow_mul,prim.pow_eq_one,one_pow,mul_one] using g.symm
  refine ⟨z^7,prim.pow_of_coprime 7 (by decide),?_⟩
  rw [← pow_mul,← pow_mul,power (7*12),power (7*48)]
  exact sub_eq_zero.mp h

theorem vacuum_zero : 60 * W 0 0 = Modular.col 0 0 := by
  norm_num [W,A,B,Modular.col,scaledS,scaledSKey]
  ring

theorem root_label {L : Type*} (e : Fin 29 ≃ L) (q : L → ℂ) (u : L)
    (h : q u = W 0 0) (v : ∀ i, 60 * q (e i) = Modular.col 0 i) : e 0 = u := by
  obtain ⟨i,hi⟩ := e.surjective u
  have m := v i
  rw [hi,h,vacuum_zero] at m
  have eq : scaledS i 0 = scaledS 0 0 := Complex.ofReal_injective m.symm
  have key := GoldenRatio.coeff eq
  have a := (show ∀ i, scaledSKey i 0 = scaledSKey 0 0 → i = 0 by decide +kernel)
    i (Prod.ext key.1 key.2)
  exact a ▸ hi

end CatLib.MoritaClassification.Palcoux
