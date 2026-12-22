/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:15:53 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Conjugation

/-! # Averaging uniformly bounded orbits in the tracial Hilbert space -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Standard
variable {A : Type} [CStarAlgebra A] (F : Standard A)

open Set

/-- Least norm in a closed convex set is attained at a single vector. -/
theorem unique_min {K : Set F.H} (conv : Convex ℝ K) (closed : IsClosed K)
    (ne : K.Nonempty) :
    ∃ ξ ∈ K, ∀ η ∈ K, ‖η‖ = ‖ξ‖ → η = ξ := by
  let : InnerProductSpace ℝ F.H := InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨ξ,hξ,h⟩ := exists_norm_eq_iInf_of_complete_convex ne closed.isComplete conv 0
  have min (z) (hz : z ∈ K) : ‖ξ‖ ≤ ‖z‖ := by
    have r : ‖(0 : F.H) - ξ‖ ≤ ‖(0 : F.H) - z‖ := h.le.trans (ciInf_le
      ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : K))
    simpa using r
  refine ⟨ξ,hξ,fun η hη eq => ?_⟩
  have v := min _ (conv hη hξ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ))] at v
  have p := parallelogram_law_with_norm_mul ℝ η ξ
  have s : 2 * ‖ξ‖ ≤ ‖η + ξ‖ := by linarith
  have t := mul_self_le_mul_self (by positivity) s
  rw [eq] at p
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (η - ξ)]))

theorem average {K : Set A} (ne : K.Nonempty) (conv : Convex ℝ K)
    (stable : ∀ (u : A), u ∈ unitary A → ∀ x ∈ K, u*x*star u ∈ K)
    (C : ℝ) (bound : ∀ x ∈ K, ∀ ξ, ‖F.R x ξ‖ ≤ C * ‖ξ‖) :
    ∃ c : ℂ, F.v (c • (1:A)) ∈ closure (F.v '' K) := by
  have cv : Convex ℝ (F.v '' K) := conv.linear_image (F.v.restrictScalars ℝ)
  obtain ⟨ξ,hξ,h⟩ := F.unique_min cv.closure isClosed_closure (ne.image _).closure
  have central (u : A) (hu : u ∈ unitary A) : F.L u (F.R (star u) ξ) = ξ := by
    apply h
    · apply map_mem_closure (f:=fun y => F.L u (F.R (star u) y)) (by fun_prop) hξ
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,stable u hu z hz,by simp [F.left,F.right,mul_assoc]⟩
    · rw [F.norm_left hu,F.norm_right (Unitary.star_mem hu)]
  have b (y : A) : ‖F.L y ξ‖ ≤ C * ‖F.v y‖ := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop : Continuous (fun z => ‖F.L y z‖))
      (continuous_const (y:=C * ‖F.v y‖))) hξ
    rintro _ ⟨z,hz,rfl⟩
    simpa [F.left,F.right] using bound z hz (F.v y)
  obtain ⟨c,rfl⟩ := F.scalar ξ central ⟨C,b⟩
  exact ⟨c,hξ⟩

end Standard

end CatLib.Subfactor
