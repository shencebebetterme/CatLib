/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:18:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaximalBasis

/-! # Integral coordinates for compact monodromy

A largest determinant among tuples drawn from the orbits of one
basis supplies the required lattice. Compactness is used on the group
and no local compactness is imposed on the coefficient field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {P V K : Type} [Group P] [TopologicalSpace P] [CompactSpace P]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [NormedField K]
  {κ : ℂ →+* K} {ρ : Representation ℂ P V}

theorem invariant_basis (h : PlaceContinuous κ ρ) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ x i j, ‖κ (b.repr (ρ x (b j)) i)‖ ≤ 1 := by
  let I := Fin (finrank ℂ V)
  let e := Module.finBasis ℂ V
  let v (y : P × I) := ρ y.1 (e y.2)
  have c : PlaceContinuous κ v := by
    intro f
    refine continuous_prod_of_discrete_right.mpr fun k => ?_
    exact h (f.comp (LinearMap.applyₗ (e k)))
  let a (i : I) := ((1 : P),i)
  have id : v ∘ a = e := funext fun i => show ρ 1 (e i) = e i by rw [map_one,End.one_apply]
  obtain ⟨b,u,hu,bd⟩ := c.maximal_basis e a id
  refine ⟨b,fun x i j => ?_⟩
  rw [← congrFun hu j]
  have eq : ρ x (v (u j)) = v (x * (u j).1,(u j).2) := by
    simp only [v,map_mul,End.mul_apply]
  exact eq.symm ▸ bd (x * (u j).1,(u j).2) i

/-- Write the action in integral matrices and retain its character. -/
theorem integral_matrices (h : PlaceContinuous κ ρ) :
    ∃ M : P →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) K,
      (∀ x i j, ‖M x i j‖ ≤ 1) ∧ (∀ x, (M x).trace = κ (character ρ x)) ∧ Continuous M := by
  obtain ⟨b,bd⟩ := invariant_basis h
  refine ⟨κ.mapMatrix.toMonoidHom.comp ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ),
    ?_,?_,?_⟩
  · intro x i j
    change ‖κ (LinearMap.toMatrix b b (ρ x) i j)‖ ≤ 1
    rw [LinearMap.toMatrix_apply]
    exact bd x i j
  · intro x
    change (κ.mapMatrix (LinearMap.toMatrix b b (ρ x))).trace = _
    rw [character,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,Matrix.trace,map_sum]
    rfl
  apply continuous_matrix
  intro i j
  change Continuous fun a => κ (LinearMap.toMatrix b b (ρ a) i j)
  simp_rw [LinearMap.toMatrix_apply]
  exact h ((b.coord i).comp (LinearMap.applyₗ (b j)))

end CatLib.Frobenius.External.Companion
