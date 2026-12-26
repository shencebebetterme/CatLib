/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.EndScalar.
-/
module
public import Canon.Lemmas.TensorCat.EndScalar

@[expose] public section
/-! # The scalar of an endomorphism: values and algebraic rules -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Basic

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar of the identity is `1`, on an object whose identity is not zero. -/
theorem endScalar_id {X : C} (hX : 𝟙 X ≠ 0) : endScalar k (𝟙 X) = 1 := by
  simpa using endScalar_smul_id k hX 1

end Basic

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable {X : C} (hX : Function.Bijective (algebraMap k (End X)))

include hX

/-- If `k → End X` is bijective, an endomorphism of `X` is determined by its scalar. -/
theorem endScalar_injective : Function.Injective fun f : X ⟶ X => endScalar k f := by
  intro f g h
  rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g]
  exact congrArg (· • 𝟙 X) h

/-- If `k → End X` is bijective, the scalar of a finite sum is the sum of the scalars. -/
theorem endScalar_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) :
    endScalar k (∑ i ∈ s, f i) = ∑ i ∈ s, endScalar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using endScalar_zero k X
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, endScalar_add hX, ih]

end Scalar

end TensorCat
