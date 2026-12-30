/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:09:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceOperators
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Group.Ultra

/-! # Finite tests for linear forms on a compact family

A basis of largest determinant gives integral coordinates, even if
the coefficient field is not locally compact. For an ultrametric norm
this lets one sample every linear form with at most dim V evaluations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {X V K I : Type} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K} {v : X → V}

theorem PlaceContinuous.maximal_basis [Fintype I] (h : PlaceContinuous κ v)
    (e : Basis I ℂ V) (a : I → X) (ha : v ∘ a = e) :
    ∃ (b : Basis I ℂ V) (u : I → X), v ∘ u = b ∧ ∀ x i, ‖κ (b.repr (v x) i)‖ ≤ 1 := by
  classical
  let F (u : I → X) := v ∘ u
  let w (u : I → X) := ‖κ (e.det (F u))‖
  have cw : Continuous w := by
    apply Continuous.norm
    simp_rw [Basis.det_apply,RingHom.map_det]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (h (e.coord i)).comp (continuous_apply j)
  obtain ⟨u,_,maximal⟩ := isCompact_univ.exists_isMaxOn ⟨a,mem_univ _⟩ cw.continuousOn
  have pos : 0 < w u := by
    apply lt_of_lt_of_le _ (maximal (mem_univ a))
    unfold w F
    rw [ha,Basis.det_self,map_one,norm_one]
    exact zero_lt_one
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr
    (show e.det (F u) ≠ 0 from fun eq => by simp [w,eq] at pos))
  let b := Basis.mk li sp.ge
  refine ⟨b,u,funext (fun i => (Basis.mk_apply li sp.ge i).symm),fun x i => ?_⟩
  have eq : e.det (F u) * b.repr (v x) i = e.det (F (Function.update u i x)) := by
    rw [show F (Function.update u i x) = Function.update (F u) i (v x) from
      Function.comp_update v u i x]
    exact LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update li sp.ge i) _
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one]
  change ‖κ (e.det (F u))‖ * ‖κ (b.repr (v x) i)‖ ≤ _
  rw [← norm_mul,← map_mul,eq]
  exact maximal (mem_univ _)

theorem PlaceContinuous.sample [FiniteDimensional ℂ V] [IsUltrametricDist K]
    (h : PlaceContinuous κ v) :
    ∃ (I : Type) (_ : Fintype I) (u : I → X), Fintype.card I ≤ finrank ℂ V ∧
      ∀ (f : Dual ℂ V) (ε : ℝ), 0 ≤ ε → (∀ i, ‖κ (f (v (u i)))‖ ≤ ε) →
        ∀ x, ‖κ (f (v x))‖ ≤ ε := by
  classical
  let W := Submodule.span ℂ (range v)
  have hv : ∀ x, v x ∈ W := fun x => Submodule.subset_span (mem_range_self x)
  let t : X → W := fun x => ⟨v x,hv x⟩
  have span : Submodule.span ℂ (range t) = ⊤ :=
    (W.span_range_subtype_eq_top_iff hv).mpr rfl
  have c : PlaceContinuous κ t := by
    intro f
    obtain ⟨g,rfl⟩ := f.exists_extend
    exact h g
  obtain ⟨I,a,_,s,li⟩ := exists_linearIndependent' ℂ t
  rw [span] at s
  have := li.finite
  let := Fintype.ofFinite I
  let e := Basis.mk li s.ge
  obtain ⟨b,u,hu,m⟩ := c.maximal_basis e a (funext fun i => (Basis.mk_apply li s.ge i).symm)
  refine ⟨I,inferInstance,u,(finrank_eq_card_basis e).symm.le.trans W.finrank_le,?_⟩
  intro f ε pos hb x
  let g := f.comp W.subtype
  change ‖κ (g (t x))‖ ≤ ε
  rw [← b.sum_repr (t x),map_sum,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos
  intro i _
  rw [map_smul,smul_eq_mul,map_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right (m x i) (norm_nonneg _)).trans ?_
  rw [one_mul]
  rw [← congrFun hu i]
  exact hb i

end CatLib.Frobenius.External.Companion
