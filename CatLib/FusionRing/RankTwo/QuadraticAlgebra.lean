/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic

/-! # Quadratic based rings with relation X² = 1 + nX -/

@[expose] public section

namespace CatLib.RankTwo
open scoped QuadraticAlgebra Classical

/-- The integral rank-two algebra with basis `1, ω` and relation `ω² = 1 + nω`. -/
abbrev K (n : ℕ) := QuadraticAlgebra ℤ 1 (n : ℤ)

/-- A based isomorphism between two normal forms preserves the coefficient of the nonunit
simple. In particular, the two realized rings `K 0` and `K 1` are distinct based rings. -/
theorem coefficient_eq_of_based_equiv {n m : ℕ} (f : K n ≃+* K m)
    (hf : f QuadraticAlgebra.omega = QuadraticAlgebra.omega) : n = m := by
  have h := congrArg f (@QuadraticAlgebra.omega_mul_omega_eq_add ℤ 1 (n : ℤ) _)
  rw [map_mul, map_add, map_zsmul, map_zsmul, map_one, hf, QuadraticAlgebra.omega_mul_omega_eq_add] at h
  have him := congrArg QuadraticAlgebra.im h
  simpa using him.symm

variable {ι A : Type*} [Fintype ι] [Ring A]

/-- A quadratic relation on a two-element integral basis gives a ring isomorphism
sending the generator to the specified second basis element. -/
theorem equiv_of_square (B : Module.Basis ι ℤ A) (e x : ι) (hne : x ≠ e)
    (hall : ∀ i : ι, i = e ∨ i = x) (he : B e = 1) (n : ℕ)
    (hsq : B x * B x = 1 + (n : ℤ) • B x) :
    ∃ f : K n ≃+* A, f QuadraticAlgebra.omega = B x := by
  classical
  let f : K n →ₐ[ℤ] A := QuadraticAlgebra.lift ⟨B x, by simpa using hsq⟩
  have univ_pair : (Finset.univ : Finset ι) = {e, x} := by ext i; simp [hall i]
  have expansion (z : A) : B.repr z e • (1 : A) + B.repr z x • B x = z := by
    simpa [univ_pair, hne.symm, he] using B.sum_repr z
  have F (z : K n) : f z = z.re • (1 : A) + z.im • B x := rfl
  have coord (r s : ℤ) (i : ι) : B.repr (r • (1 : A) + s • B x) i =
      r * (if e = i then 1 else 0) + s * (if x = i then 1 else 0) := by
    rw [← he]
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  have inj : Function.Injective f := by
    intro z w h
    rw [F, F] at h
    apply QuadraticAlgebra.ext
    · have hcoord := congrArg (fun t => B.repr t e) h
      simpa only [coord, ite_true, ite_false, hne, mul_one, mul_zero, add_zero] using hcoord
    · have hcoord := congrArg (fun t => B.repr t x) h
      simpa only [coord, ite_true, ite_false, hne.symm, mul_zero, mul_one, zero_add] using hcoord
  have sur : Function.Surjective f := fun z => ⟨⟨B.repr z e, B.repr z x⟩, expansion z⟩
  refine ⟨(AlgEquiv.ofBijective f ⟨inj, sur⟩).toRingEquiv, ?_⟩
  change f QuadraticAlgebra.omega = _
  simp [F]

end CatLib.RankTwo
