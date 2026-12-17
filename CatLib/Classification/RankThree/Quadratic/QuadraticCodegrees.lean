/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticCompletion
public import CatLib.Classification.RankThree.Quadratic.QuadraticRows

/-! # The three codegrees in a quadratic character orbit -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open Matrix IntermediateField
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {k l m n : ℤ} {a : Fin 3 → ℂ}

/-- The integer character and the two quadratic embeddings give all three
codegrees with their reciprocals and their sum, including repeated codegrees. -/
theorem SignedCharacter.quadratic_codegrees (ha : SignedCharacter k l m n a)
    (assoc : k^2+l^2=k*n+l*m+1) (τ : ℂ ≃+* ℂ) (diff : τ ∘ a ≠ a) (nz : a ⬝ᵥ a ≠ 0)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (values : ∀ i, a i ∈ L)
    (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z) :
    ∃ x y : ℤ, let d := a ⬝ᵥ a
               let g : ℤ := 1+x^2+y^2
               SignedCharacter k l m n ![1,(x:ℂ),(y:ℂ)] ∧ 2 ≤ g ∧
               d⁻¹+(τ d)⁻¹+(g:ℂ)⁻¹ = 1 ∧
               d+τ d+(g:ℂ) = ((7+3*k^2+3*l^2+m^2+n^2 : ℤ):ℂ) := by
  obtain ⟨u,hu⟩ := ha.quadratic_integer_character assoc τ diff L values pair
  let w (i : Fin 3) : ℂ := u i
  let R : Matrix (Fin 3) (Fin 3) ℂ := ![a,τ∘a,w]
  have hu0 : u 0 = 1 := by exact_mod_cast hu.unit
  have fixed : τ ∘ w = w := funext fun i => map_intCast τ (u i)
  have neq : a ≠ w := by intro eq; exact diff ((congrArg (τ ∘ ·) eq).trans (fixed.trans eq.symm))
  have neq' : τ ∘ a ≠ w := by
    intro eq
    exact neq (funext fun i => τ.injective ((congrFun eq i).trans (congrFun fixed i).symm))
  have inj : Function.Injective R := by
    intro i j H
    fin_cases i <;> fin_cases j <;> simp_all [R,Ne.symm neq,Ne.symm neq',Ne.symm diff]
  have map : SignedCharacter k l m n (τ ∘ a) :=
    ⟨by simpa using congrArg τ ha.unit,by simpa using congrArg τ ha.xx,
     by simpa using congrArg τ ha.yy,by simpa using congrArg τ ha.xy⟩
  have rows (i : Fin 3) : SignedCharacter k l m n (R i) := by
    fin_cases i <;> first | exact ha | exact map | exact hu
  let d := a ⬝ᵥ a
  let g := 1+(u 1)^2+(u 2)^2
  have wd : w ⬝ᵥ w = (g:ℂ) := by simp [w,g,dotProduct,Fin.sum_univ_three,hu0,pow_two]
  have dag : (τ∘a) ⬝ᵥ (τ∘a) = τ d := by simp [dotProduct,d]
  have gpos : 2 ≤ g := by
    have hh : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra! h
      have H := hu.xx
      simp [h.1,h.2] at H
    rcases hh with h | h
    · have p := sq_pos_of_ne_zero h
      have q := sq_nonneg (u 2)
      dsimp only [g]; omega
    · have p := sq_pos_of_ne_zero h
      have q := sq_nonneg (u 1)
      dsimp only [g]; omega
  have wn : w ⬝ᵥ w ≠ 0 := by rw [wd]; exact_mod_cast (show g ≠ 0 by omega)
  have nonzero (i : Fin 3) : R i ⬝ᵥ R i ≠ 0 := by
    fin_cases i
    · exact nz
    · change (τ∘a) ⬝ᵥ (τ∘a) ≠ 0
      rw [dag]; exact (_root_.map_ne_zero τ).mpr nz
    · exact wn
  obtain ⟨recip,sum⟩ := codegree_rows R rows inj nonzero
  have roweq : w = ![1,(u 1:ℂ),(u 2:ℂ)] := by funext j; fin_cases j <;> simp [w,hu0]
  have coef : 9+(l+m)^2+(k+n)^2 = 7+3*k^2+3*l^2+m^2+n^2 := by linear_combination -2*assoc
  refine ⟨u 1,u 2,roweq ▸ hu,gpos,?_,?_⟩
  · simpa only [Fin.sum_univ_three,show R 0 = a from rfl,show R 1 = τ∘a from rfl,show R 2 = w from rfl,
      dag,wd,d] using recip
  · rw [coef] at sum
    simpa only [Fin.sum_univ_three,show R 0 = a from rfl,show R 1 = τ∘a from rfl,show R 2 = w from rfl,
      dag,wd,d] using sum

end CatLib.RankThree
