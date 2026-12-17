/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:03:53 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

/-! # Derivations and points of a finite algebra

Two elementary criteria used in finite Tannaka reconstruction. Over an
algebraically closed field a finite commutative algebra with zero tangent
spaces is separated by its characters. In characteristic zero, a derivation
of a finite algebra vanishes after evaluation at every field-valued point.
Together they give a way to detect reducedness by translations.
-/

@[expose] public section
noncomputable section
open Module
namespace CatLib.Tannaka

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A tangent vector at `χ : A → k` obeys the Leibniz rule at `χ`.
If all these vectors vanish then `ker χ = (ker χ)²`. -/
theorem kernel_le_square_of_no_tangent (χ : A →ₐ[k] k)
    (h : ∀ d : Dual k A, (∀ a b, d (a*b) = χ a * d b + d a * χ b) → d = 0)
    (I : Ideal A) (mem : ∀ a : A, a ∈ I ↔ χ a = 0) : I ≤ I * I := by
  let δ := LinearMap.id (R := k) (M := A) - (Algebra.linearMap k A).comp χ.toLinearMap
  have δ_apply (a : A) : δ a = a - algebraMap k A (χ a) := rfl
  have inside (a : A) : δ a ∈ I := (mem _).mpr (by simp [δ_apply])
  intro a ha
  by_contra hn
  let J := (I * I).restrictScalars k
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show a ∉ J from hn) inferInstance
  have prod (x y : A) : f (δ x * δ y) = 0 := by
    have hxy : f (δ x * δ y) ∈ J.map f :=
      ⟨_, Ideal.mul_mem_mul (inside x) (inside y), rfl⟩
    rwa [hf, Submodule.mem_bot] at hxy
  have zero : f.comp δ = 0 := by
    apply h
    intro x y
    have eq : δ (x*y) = δ x * δ y + χ x • δ y + χ y • δ x := by
      simp only [δ_apply, map_mul, Algebra.smul_def]
      ring
    simp only [LinearMap.comp_apply, eq, map_add, prod, map_smul, smul_eq_mul, zero_add]
    rw [mul_comm (χ y)]
  have z := DFunLike.congr_fun zero a
  exact hfa (by simpa [δ_apply, (mem a).mp ha] using z)

/-- If every tangent space `Derₖ(A,kχ)` vanishes then the characters
`A →ₐ[k] k` separate elements of the finite algebra `A`. -/
theorem character_separates [IsAlgClosed k] [FiniteDimensional k A]
    (h : ∀ (χ : A →ₐ[k] k) (d : Dual k A),
      (∀ a b, d (a*b) = χ a * d b + d a * χ b) → d = 0)
    (x : A) (hx : x ≠ 0) : ∃ χ : A →ₐ[k] k, χ x ≠ 0 := by
  let J : Ideal A := LinearMap.ker (LinearMap.mulRight A x)
  have proper : J ≠ ⊤ := fun he => hx (by
    have one : 1 ∈ J := he ▸ Submodule.mem_top
    change (1 : A) * x = 0 at one
    simpa using one)
  obtain ⟨I, hI, le⟩ := Ideal.exists_le_maximal J proper
  let e : k ≃ₐ[k] A ⧸ I := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I)
  have mem (a : A) : a ∈ I ↔ χ a = 0 := by
    change a ∈ I ↔ e.symm (Ideal.Quotient.mk I a) = 0
    rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k _
  obtain ⟨r, hr, kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I I (IsNoetherian.noetherian I) (kernel_le_square_of_no_tangent χ (h χ) I mem)
  refine ⟨χ, fun hz => hI.ne_top (I.eq_top_iff_one.mpr ?_)⟩
  have rx : r ∈ I := le (show r ∈ J from kill x ((mem x).mpr hz))
  simpa using I.sub_mem rx hr

/-- The `n`-th derivative of `xⁿ a` at a zero of `x` is `n! (Dx)ⁿ a`
at that point. -/
theorem iterate_at_zero (D : Derivation k A A) (χ : A →ₐ[k] k)
    (x : A) (hx : χ x = 0) (n : ℕ) (a : A) :
    χ ((D.toLinearMap ^ n) (x^n * a)) = (n.factorial : k) * χ (D x) ^ n * χ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have eq : D (x^(n+1) * a) = x^n * (x * D a + (n+1 : ℕ) • (D x * a)) := by
      rw [D.leibniz, D.leibniz_pow, Nat.add_sub_cancel, pow_succ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [pow_succ, Module.End.mul_apply]
    change χ ((D.toLinearMap ^ n) (D (x^(n+1)*a))) = _
    rw [eq, ih]
    simp only [map_add, map_mul, map_natCast, hx, zero_mul, zero_add, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- In characteristic zero a derivation of a finite commutative algebra
preserves the kernel of each character, and `χ ∘ D = 0`. -/
theorem character_derivation_eq_zero [CharZero k] [FiniteDimensional k A]
    (D : Derivation k A A) (χ : A →ₐ[k] k) (a : A) : χ (D a) = 0 := by
  let x := a - algebraMap k A (χ a)
  have hx : χ x = 0 := by simp [x]
  let T := (LinearMap.mulLeft k x).dualMap
  have eval (n : ℕ) (f : Dual k A) (b : A) : (T ^ n) f b = f (x^n * b) := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      change (T ^ n) f (x*b) = _
      rw [ih, pow_succ, mul_assoc]
  obtain ⟨n, _, hn⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ T
  let f := χ.toLinearMap.comp (D.toLinearMap ^ n)
  have inKer : f ∈ LinearMap.ker (T ^ n) := by
    rw [hn, LinearMap.mem_ker]
    ext b
    rw [eval, pow_succ, mul_assoc]
    change χ ((D.toLinearMap ^ n) (x^n * (x*b))) = 0
    rw [iterate_at_zero D χ x hx, map_mul, hx, zero_mul, mul_zero]
  have zero := DFunLike.congr_fun (LinearMap.mem_ker.mp inKer) (1 : A)
  rw [eval] at zero
  change χ ((D.toLinearMap ^ n) (x^n * 1)) = 0 at zero
  rw [iterate_at_zero D χ x hx, map_one, mul_one] at zero
  have ne : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hdx := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp zero).resolve_left ne)
  simpa [x] using hdx

end CatLib.Tannaka
