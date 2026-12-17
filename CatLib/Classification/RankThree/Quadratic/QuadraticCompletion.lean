/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticCharacters
public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings

/-! # The integral character in the quadratic branch -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {k l m n : ℤ} {a : Fin 3 → ℂ}

private theorem SignedCharacter.mapComplex (ha : SignedCharacter k l m n a) (τ : ℂ ≃+* ℂ) :
    SignedCharacter k l m n (τ ∘ a) :=
  ⟨by simpa using congrArg τ ha.unit,by simpa using congrArg τ ha.xx,
   by simpa using congrArg τ ha.yy,by simpa using congrArg τ ha.xy⟩

private theorem SignedCharacter.swap {F : Type*} [Field F] [CharZero F] {v : Fin 3 → F}
    (h : SignedCharacter k l m n v) : SignedCharacter l k n m ![v 0,v 2,v 1] :=
  ⟨h.unit,by simpa [add_assoc,add_left_comm,add_comm] using h.yy,
    by simpa [add_assoc,add_left_comm,add_comm] using h.xx,by simpa [mul_comm,add_comm] using h.xy⟩

private theorem completion_of_first (ha : SignedCharacter k l m n a) (hk : k ≠ 0)
    (assoc : k^2+l^2=k*n+l*m+1) (τ : ℂ ≃+* ℂ) (diff : τ ∘ a ≠ a)
    (integerTrace : ∀ i, ∃ z : ℤ, (z : ℂ) = a i+τ (a i)) :
    ∃ v : Fin 3 → ℤ, SignedCharacter k l m n (fun i => (v i : ℂ)) := by
  obtain ⟨T,hT⟩ := integerTrace 1
  let x : ℤ := m+l-T
  let y : ℚ := ((x:ℚ)^2-1-(m:ℚ)*x)/k
  have xeq : (m:ℂ)+l-a 1-τ (a 1) = (x:ℂ) := by dsimp [x]; push_cast; linear_combination hT
  have third := ha.third_character (ha.mapComplex τ) (ha.ne_first (ha.mapComplex τ) hk (Ne.symm diff)) hk assoc
  dsimp only [Function.comp_apply] at third
  rw [xeq] at third
  have yeq : (y : ℂ) = ((x:ℂ)^2-1-(m:ℂ)*x)/k := by simp [y]
  rw [← yeq] at third
  have yi : IsIntegral ℤ (y:ℂ) := third.coordinate_integral 2
  have iy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp yi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp iy
  change (z : ℚ) = y at hz
  refine ⟨![1,x,z],?_⟩
  convert third using 1
  funext i
  fin_cases i <;> simp
  exact_mod_cast hz

/-- A conjugate pair of distinct characters of a quadratic signed presentation
leaves a character whose three values are rational integers. -/
theorem SignedCharacter.quadratic_integer_character (ha : SignedCharacter k l m n a)
    (assoc : k^2+l^2=k*n+l*m+1) (τ : ℂ ≃+* ℂ) (diff : τ ∘ a ≠ a)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (values : ∀ i, a i ∈ L)
    (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z) :
    ∃ v : Fin 3 → ℤ, SignedCharacter k l m n (fun i => (v i : ℂ)) := by
  have ints (i : Fin 3) : ∃ z : ℤ, (z : ℂ) = a i+τ (a i) := by
    obtain ⟨z,_,hz,_⟩ := quadratic_trace_norm_integers L pair (values i) (ha.coordinate_integral i)
    exact ⟨z,hz⟩
  by_cases hk : k = 0
  · have hl : l ≠ 0 := by intro h; simp [hk,h] at assoc
    let w : Fin 3 → ℂ := ![a 0,a 2,a 1]
    have moved : τ ∘ w ≠ w := by
      intro eq
      apply diff
      funext i
      fin_cases i
      · exact congrFun eq 0
      · exact congrFun eq 2
      · exact congrFun eq 1
    have tr (i : Fin 3) : ∃ z : ℤ, (z:ℂ) = w i+τ (w i) := by
      fin_cases i <;> first | exact ints 0 | exact ints 2 | exact ints 1
    obtain ⟨u,uh⟩ := completion_of_first ha.swap hl (by linarith only [assoc]) τ moved tr
    refine ⟨![u 0,u 2,u 1],?_⟩
    convert uh.swap using 1
    funext i
    fin_cases i <;> rfl
  · exact completion_of_first ha hk assoc τ diff ints

end CatLib.RankThree
