/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.Pivotal.Linear.
-/
module
/-
Additivity and linearity of traces and partial traces; traces over decompositions.
-/
public import Canon.Lemmas.Pivotal.Linear
public import Canon.Lemmas.Pivotal.Trace.Additional

@[expose] public section
/-! # Traces in preadditive and linear monoidal categories -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

section additive

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right partial trace is additive. -/
theorem rightPartialTrace_add {V W : C} (g h : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' (g + h) = rightPartialTrace X X' g + rightPartialTrace X X' h := by
  simp [rightPartialTrace]

/-- The left partial trace is additive. -/
theorem leftPartialTrace_add {V W : C} (g h : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (g + h) = leftPartialTrace X X' g + leftPartialTrace X X' h := by
  simp [leftPartialTrace]

end additive

section linear

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The left partial trace is `k`-linear. -/
theorem leftPartialTrace_smul {V W : C} (a : k) (h : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (a • h) = a • leftPartialTrace X X' h := by
  simp [leftPartialTrace]

end linear

section decomposition

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
variable {J : Type*} (s : Finset J) (Z Z' : J → C) [∀ j, ExactPairing (Z j) (Z' j)]
  [∀ j, ExactPairing (Z' j) (Z j)]

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, and the mates of the `p j` agree, the
right trace of `f : X ⟶ X` is the sum of the right traces of the compressions
`q j ≫ f ≫ p j`. -/
theorem rightTrace_eq_sum_of_decomposition (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X)
    (hp : ∀ j, MatesAgree X X' (Z j) (Z' j) (p j)) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) :
    rightTrace X X' f = ∑ j ∈ s, rightTrace (Z j) (Z' j) (q j ≫ f ≫ p j) := by
  calc
    rightTrace X X' f = rightTrace X X' ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, rightTrace X X' (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, rightTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rightTrace_cyclic X X' (Z j) (Z' j) (p j) (hp j)]
      simp

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, and the mates of the `p j` agree, the
left trace of `f : X ⟶ X` is the sum of the left traces of the compressions
`q j ≫ f ≫ p j`. -/
theorem leftTrace_eq_sum_of_decomposition (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X)
    (hp : ∀ j, MatesAgree X X' (Z j) (Z' j) (p j)) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) :
    leftTrace X X' f = ∑ j ∈ s, leftTrace (Z j) (Z' j) (q j ≫ f ≫ p j) := by
  calc
    leftTrace X X' f = leftTrace X X' ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, leftTrace X X' (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, leftTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [leftTrace_cyclic X X' (Z j) (Z' j) (p j) (hp j)]
      simp

end decomposition

end Pivotal
