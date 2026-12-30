/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:11:02 +08:00
-/
import integrations.gln.CurveTrace
import CatLib.FusionCategory.Frobenius.GeometricQuotient

/-! # Coefficient fields for diagonal blocks

Only finitely many new entries are needed to apply a linear map of
operator spaces, including the projection to a quotient representation.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module

variable {A V W : Type} [Group A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
local notation "L" => PadicAlgCl ℓ

theorem FiniteCoefficients.map (f : FiniteCoefficients κ ρ)
    (U : End ℂ V →ₗ[ℂ] End ℂ W) (h : ∀ a, τ a = U (ρ a)) : FiniteCoefficients κ τ := by
  obtain ⟨E,d,m⟩ := f
  let I := Fin (finrank ℂ V)
  let J := Fin (finrank ℂ W)
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)
  let B (i j : I) := e.symm (Matrix.single i j 1)
  let t := Set.range fun x : I × I × J × J =>
    matrixPlace W κ (U (B x.1 x.2.1)) x.2.2.1 x.2.2.2
  have : Finite t := (Set.finite_range _).to_subtype
  let R := IntermediateField.adjoin ℚ_[ℓ] t
  have : FiniteDimensional ℚ_[ℓ] R := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨E ⊔ R,IntermediateField.finiteDimensional_sup E R,fun a k l => ?_⟩
  have eq : ρ a = ∑ i : I, ∑ j : I, (e (ρ a) i j) • B i j := by
    apply e.injective
    simp only [B,map_sum,map_smul,AlgEquiv.apply_symm_apply,Matrix.smul_single,
      smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [h,eq]
  simp only [map_sum,map_smul,matrixPlace.smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply IntermediateField.sum_mem
  intro i _
  apply IntermediateField.sum_mem
  intro j _
  apply IntermediateField.mul_mem
  · exact (show E ≤ E ⊔ R from le_sup_left) (m a i j)
  · exact (show R ≤ E ⊔ R from le_sup_right)
      (IntermediateField.subset_adjoin _ _ ⟨(i,j,k,l),rfl⟩)

end CatLib.Frobenius.Gln
