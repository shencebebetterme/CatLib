/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:22:46 +08:00
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Completeness of a character table on a finite integral basis -/

@[expose] public section
noncomputable section
namespace CatLib
variable {A ι τ : Type*} [Ring A] [Fintype ι]

/-- Distinct ring characters have linearly independent rows of values on any
finite integral basis. Extending a row linearly recovers the original function,
where Dedekind's independence of multiplicative characters applies. -/
theorem characterRows_linearIndependent (B : Module.Basis ι ℤ A) (χ : τ → A →+* ℂ)
    (inj : Function.Injective χ) : LinearIndependent ℂ (fun t i => χ t (B i)) := by
  classical
  let extend : (ι → ℂ) →ₗ[ℂ] (A → ℂ) := {
    toFun := fun v a => ∑ i, (B.repr a i : ℂ) * v i
    map_add' := by intro v w; funext a; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro z v; funext a; simp [Finset.mul_sum,mul_left_comm] }
  apply LinearIndependent.of_comp extend
  have recover (t : τ) : extend (fun i => χ t (B i)) = χ t := by
    ext a
    change ∑ i, (B.repr a i : ℂ) * χ t (B i) = χ t a
    conv_rhs => rw [← B.sum_repr a,map_sum]
    simp [zsmul_eq_mul]
  let h (t : τ) : A →* ℂ := (χ t).toMonoidHom
  have hinj : Function.Injective h := fun i j eq => inj (RingHom.ext (fun a => DFunLike.congr_fun eq a))
  have indep := (linearIndependent_monoidHom A ℂ).comp h hinj
  have rows : (extend ∘ (fun t i => χ t (B i))) = (fun t => (h t : A → ℂ)) := funext recover
  rw [rows]
  exact indep

/-- At most as many distinct complex ring characters as integral basis elements. -/
theorem card_le_of_distinct_characters [Fintype τ] (B : Module.Basis ι ℤ A) (χ : τ → A →+* ℂ)
    (inj : Function.Injective χ) : Fintype.card τ ≤ Fintype.card ι := by
  simpa using (characterRows_linearIndependent B χ inj).fintype_card_le_finrank

/-- Any family of rank many distinct characters exhausts all ring characters. -/
theorem characters_exhaustive [Fintype τ] (B : Module.Basis ι ℤ A) (χ : τ → A →+* ℂ)
    (inj : Function.Injective χ) (card : Fintype.card τ = Fintype.card ι) :
    Function.Surjective χ := by
  classical
  intro ψ
  by_contra! missing
  let ρ : Option τ → A →+* ℂ := Option.elim' ψ χ
  have hi : Function.Injective ρ := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim (missing j h.symm)
    · exact False.elim (missing i h)
    · exact congrArg some (inj h)
  have count := card_le_of_distinct_characters B ρ hi
  simp [card] at count

end CatLib

