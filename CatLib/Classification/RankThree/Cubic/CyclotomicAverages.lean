/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicCodegrees
public import CatLib.Classification.RankThree.Codegrees.CodegreeGalois

/-! # Cubic Galois averages of the rank-three characters

The three conjugates of a character with cubic codegree are orthogonal.
The inverse of the character matrix shows that averaging a coordinate
divided by its codegree gives one at the unit and zero at either nonunit.
-/

@[expose] public section
noncomputable section

open Matrix IntermediateField Polynomial
open scoped Matrix IntermediateField

namespace CatLib.RankThree.Parameters

variable {Ω : Type*} [Field Ω] [CharZero Ω] {p : Parameters}

/-- For every character, its squared length is an eigenvalue of the actual
Casimir matrix and hence a root of the codegree polynomial. -/
theorem CharacterEquations.codegree_isRoot {a : Fin 3 → Ω} (ha : p.CharacterEquations a) :
    aeval (a ⬝ᵥ a) (p.codegreePolynomial.map (Int.castRingHom ℚ)) = 0 := by
  let M := p.casimirMatrix.map (Int.castRingHom Ω)
  let d := a ⬝ᵥ a
  have dim : d = 3 + ((p.l : Ω) + p.m) * a 1 + ((p.k : Ω) + p.n) * a 2 := by
    simp only [d,dotProduct, Fin.sum_univ_three, ha.unit, one_mul]
    linear_combination ha.xx + ha.yy
  have eigen : M *ᵥ a = d • a := by
    funext i
    rw [dim]
    fin_cases i <;>
      simp [M,casimirMatrix,leftX,leftY,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
        Matrix.ofNat_apply,ha.unit, zsmul_eq_mul] <;>
      first | (solve | ring)
            | linear_combination -((p.l : Ω) + p.m) * ha.xx - ((p.k : Ω) + p.n) * ha.xy
            | linear_combination -((p.l : Ω) + p.m) * ha.xy - ((p.k : Ω) + p.n) * ha.yy
  have nz : a ≠ 0 := fun eq => one_ne_zero (ha.unit.symm.trans (congrFun eq 0))
  have hv := Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector M.mulVecLin d a from ⟨Module.End.mem_eigenspace_iff.mpr eigen,nz⟩)
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hv
  rw [Matrix.charpoly_mulVecLin] at root
  change (p.casimirMatrix.map (Int.castRingHom Ω)).charpoly.eval d = 0 at root
  rw [p.casimirMatrix.charpoly_map] at root
  have cast : (algebraMap ℚ Ω).comp (Int.castRingHom ℚ) = Int.castRingHom Ω := Subsingleton.elim _ _
  simpa [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, cast, ← p.casimir_charpoly, d] using root

/-- Orthogonality of the three conjugate rows implies all three weighted
column orthogonality identities. -/
theorem weighted_columns_of_orthogonality {a : Fin 3 → Ω} (hu : a 0 = 1)
    (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω)) (hd : a ⬝ᵥ a ≠ 0)
    (horth : ∀ i k, i ≠ k → ((τ i) ∘ a) ⬝ᵥ ((τ k) ∘ a) = 0) (j : Fin 3) :
    (∑ i, τ i (a j / (a ⬝ᵥ a))) = if j = 0 then 1 else 0 := by
  classical
  let R : Matrix (Fin 3) (Fin 3) Ω := fun i k => τ i (a k)
  let D (i : Fin 3) := τ i (a ⬝ᵥ a)
  let B := R.transpose * diagonal (fun i => (D i)⁻¹)
  have hb (u i : Fin 3) : B u i = R i u * (D i)⁻¹ := Matrix.mul_diagonal _ _ _ _
  have hdia (i : Fin 3) : R i ⬝ᵥ R i = D i := by simp [R, D, dotProduct]
  have hn (i : Fin 3) : D i ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have inv₁ : R * B = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    simp_rw [hb, ← mul_assoc]
    rw [← Finset.sum_mul]
    change (R i ⬝ᵥ R k) * _ = _
    by_cases e : i = k
    · subst k
      simp [hdia, hn]
    · rw [show R i ⬝ᵥ R k = 0 from horth i k e]
      simp [e]
  have inv₂ : B * R = 1 := mul_eq_one_comm.mp inv₁
  have ortho := congrArg (fun M : Matrix (Fin 3) (Fin 3) Ω => M 0 j) inv₂
  simp only [Matrix.mul_apply, hb, show ∀ i, R i 0 = 1 from fun i => by simp [R,hu], one_mul] at ortho
  simpa [D,R,map_div₀,div_eq_mul_inv, mul_comm,Matrix.one_apply,eq_comm] using ortho

/-- The conjugates of an unsigned based character have the required
orthogonality whenever their codegrees are distinct. -/
theorem CharacterEquations.weighted_columns {a : Fin 3 → Ω} (ha : p.CharacterEquations a)
    (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω))
    (hd : a ⬝ᵥ a ≠ 0) (distinct : Function.Injective (fun i => τ i (a ⬝ᵥ a))) (j : Fin 3) :
    (∑ i, τ i (a j / (a ⬝ᵥ a))) = if j = 0 then 1 else 0 := by
  apply weighted_columns_of_orthogonality ha.unit τ hd
  intro i k hi
  apply (ha.map (τ i).toRingEquiv).orthogonal (ha.map (τ k).toRingEquiv)
  intro eq
  apply hi (distinct ?_)
  simpa [dotProduct] using congrArg (fun v : Fin 3 → Ω => v ⬝ᵥ v) eq

/-- An embedding on a simple field extension is determined by its value on
the primitive element. -/
theorem distinct_cubic_conjugates {d : Ω} (σ : Fin 3 ≃ (ℚ⟮d⟯ →ₐ[ℚ] Ω))
    (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω)) (hτ : ∀ i (x : ℚ⟮d⟯), τ i x = σ i x) :
    Function.Injective (fun i => τ i d) := by
  intro i j he
  apply σ.injective
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro x hx
  have eq : x = d := hx
  subst x
  exact (hτ i ⟨d,mem_adjoin_simple_self ℚ d⟩).symm.trans (he.trans (hτ j ⟨d,mem_adjoin_simple_self ℚ d⟩))

/-- Fixed indicators stay outside the cubic averaging sum. The unit
coordinate survives and the two nonunit coordinates have zero coefficient. -/
theorem CharacterEquations.average_fixed {a : Fin 3 → Ω} (ha : p.CharacterEquations a)
    (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω))
    (hd : a ⬝ᵥ a ≠ 0) (distinct : Function.Injective (fun i => τ i (a ⬝ᵥ a)))
    (v : Fin 3 → Ω) (hv : ∀ i j, τ i (v j) = v j) :
    ∑ i, τ i (∑ j, (a j / (a ⬝ᵥ a)) * v j) = v 0 := by
  simp_rw [map_sum,map_mul,hv]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ha.weighted_columns τ hd distinct]
  simp

/-- For an irreducible codegree cubic, the same three lifts work at all six
even orders. The average of any normalized indicator combination is its
unit indicator. -/
theorem CharacterEquations.cubic_indicator_averages [Normal ℚ Ω] [IsAlgClosed Ω]
    {a : Fin 3 → Ω} (ha : p.CharacterEquations a) (hc : p.IsCubic) :
    ∃ τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω),
      (∀ j, (∑ i, τ i (a j / (a ⬝ᵥ a))) = if j = 0 then 1 else 0) ∧
      ∀ r, 1 ≤ r → r ≤ 6 → ∀ v : Fin 3 → indicatorField Ω r,
        (∑ i, τ i (∑ j, (a j / (a ⬝ᵥ a)) * (v j : Ω))) = v 0 := by
  let d := a ⬝ᵥ a
  have deg := p.codegreeField_finrank hc ha.codegree_isRoot
  have hd : d ≠ 0 := by
    intro h
    change Module.finrank ℚ ℚ⟮d⟯ = 3 at deg
    rw [h] at deg
    rw [adjoin_simple_eq_bot_iff.mpr (zero_mem _), IntermediateField.finrank_bot] at deg
    contradiction
  obtain ⟨σ,τ,hτ,hv⟩ := p.codegreeField_three_lifts hc ha.codegree_isRoot
  have hi := distinct_cubic_conjugates σ τ hτ
  exact ⟨τ, ha.weighted_columns τ hd hi, fun r hr hr' v =>
    ha.average_fixed τ hd hi (fun j => v j) (fun i j => hv i r hr hr' (v j))⟩

end CatLib.RankThree.Parameters
