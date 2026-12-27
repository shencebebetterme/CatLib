/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:33 +08:00
-/
import CatLib.FusionCategory.Grading.CategoricalBurnside

open CatLib CategoryTheory MonoidalCategory

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

example {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^r * q^s : ℕ) : ℝ)) :
    IsSolvableFusion k C :=
  solvable_of_two_prime_dimension hp hq dim

example {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = (p : ℝ)^r * (q : ℝ)^s) :
    IsWeaklyGroupTheoreticalFusion k C :=
  weaklyGroupTheoretical_of_solvable k
    (solvable_of_two_prime_dimension (a := r) (b := s) hp hq (by simpa using dim))

example {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (pos : 0 < r + s)
    (dim : fusionGlobalFPDim (C := C) k = (p : ℝ)^r * (q : ℝ)^s) :
    ∃ X : C, IsTensorInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  obtain ⟨X,inv,ne⟩ := exists_nontrivial_invertible_of_two_prime_dimension
    (k := k) (C := C) hp hq pos (by simpa using dim)
  exact ⟨X,inv,⟨fun f => ne ⟨f⟩⟩⟩

example (dim : fusionGlobalFPDim (C := C) k = 1) : IsSolvableFusion k C :=
  solvable_of_two_prime_dimension (a := 0) (b := 0) Nat.prime_two Nat.prime_two (by simpa using dim)

example (dim : fusionGlobalFPDim (C := C) k = 72) : IsSolvableFusion k C :=
  solvable_of_two_prime_dimension (a := 3) (b := 2) Nat.prime_two Nat.prime_three
    (by norm_num; exact dim)

#print axioms IsIntegralFusion.pointed_of_small
#print axioms ClosedSimpleClasses.two_prime_dimension
#print axioms ClosedSimpleClasses.nilpotent_of_adjoint_le
#print axioms ClosedSimpleClasses.transparent_invertibles_in_centralizer
#print axioms tannakian_of_two_prime_transparent_invertibles
#print axioms nilpotent_or_tannakian_of_two_prime_dimension
#print axioms integral_or_binary_grading
#print axioms solvable_of_two_prime_dimension
#print axioms exists_nontrivial_invertible_of_two_prime_dimension
