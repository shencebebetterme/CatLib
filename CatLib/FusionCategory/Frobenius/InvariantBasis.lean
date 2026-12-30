/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:18:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceOperators
public import Mathlib.LinearAlgebra.Determinant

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
  let F (u : I → P × I) := v ∘ u
  let w (u : I → P × I) := ‖κ (e.det (F u))‖
  have cw : Continuous w := by
    apply Continuous.norm
    simp_rw [Basis.det_apply,RingHom.map_det]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    have c : Continuous (fun y : P × I => κ (e.coord i (v y))) := by
      refine continuous_prod_of_discrete_right.mpr fun k => ?_
      exact h ((e.coord i).comp (LinearMap.applyₗ (e k)))
    exact c.comp (continuous_apply j)
  let a (i : I) := ((1 : P),i)
  obtain ⟨u,_,maximal⟩ := isCompact_univ.exists_isMaxOn ⟨a,mem_univ _⟩ cw.continuousOn
  have pos : 0 < w u := by
    apply lt_of_lt_of_le _ (maximal (mem_univ a))
    have id : F a = e := funext fun i => show ρ 1 (e i) = e i by rw [map_one,End.one_apply]
    unfold w
    rw [id,Basis.det_self,map_one,norm_one]
    exact zero_lt_one
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr
    (show e.det (F u) ≠ 0 from fun eq => by simp [w,eq] at pos))
  let b := Basis.mk li sp.ge
  refine ⟨b,fun x i j => ?_⟩
  let t := Function.update u i (x * (u j).1,(u j).2)
  have up : F t = Function.update (F u) i (ρ x (b j)) := by
    funext k
    by_cases e' : k = i
    · subst k
      simp only [F,t,Function.comp_apply,Function.update_self,v,map_mul,End.mul_apply,b,Basis.mk_apply]
    simp [F,t,e']
  have eq : e.det (F u) * b.repr (ρ x (b j)) i = e.det (F t) := by
    rw [up]
    exact LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update li sp.ge i) _
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one]
  change ‖κ (e.det (F u))‖ * ‖κ (b.repr (ρ x (b j)) i)‖ ≤ _
  rw [← norm_mul,← map_mul,eq]
  exact maximal (mem_univ _)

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
