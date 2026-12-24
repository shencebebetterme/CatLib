/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:09:15 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Biprojection

/-! # Fusion-closed sets of atoms

A biprojection determines a fusion-closed subset of the support of
the standard basis. Conversely multiplicative weights turn its
indicator into a biprojection. This gives the correspondence in
Liu–Palcoux–Wu, §6, for coordinate ideals.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

structure FusionSupport (s : Set I) : Prop where
  unit : P.unit ∈ s
  dual : ∀ ⦃i⦄, i ∈ s → P.dual i ∈ s
  product : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → 0 < P.kernel i j k → k ∈ s

omit [Fintype I] in
theorem support_indicator (s : Set I) : Function.support (indicator s) = s :=
  Set.ext fun _ => indicator_ne_zero

omit [Fintype I] in
theorem support_point (i : I) : Function.support (point i) = {i} := by
  ext j
  simp [point_apply]

theorem kernel_unit_pos (i : I) : 0 < P.kernel i P.unit i := by
  have h := P.point_convolution i P.unit i
  rw [P.convolution_unit,point_self,mul_one] at h
  rw [← Complex.ofReal_injective h]
  exact P.measure_pos _

theorem kernel_unit_left_pos (i : I) : 0 < P.kernel P.unit i i := by
  have h := P.point_convolution P.unit i i
  rw [P.unit_convolution,point_self,mul_one] at h
  rw [← Complex.ofReal_injective h]
  exact P.measure_pos _

variable {P} {s : Set I} {b : I → ℂ}

theorem Biprojection.support (h : P.Biprojection b) : P.FusionSupport (Function.support b) where
  unit := show b P.unit ≠ 0 from h.unit.symm ▸ one_ne_zero
  dual := by
    intro i hi
    change b (P.dual i) ≠ 0
    rw [← h.adjoint,P.adjoint_apply,P.dual_involutive,star_ne_zero]
    exact hi
  product := by
    intro i j k hi hj hk
    have n := (P.convolution_ne_iff (projection_nonneg h.projection)
      (projection_nonneg h.projection) k).mpr ⟨i,j,hi,hj,hk⟩
    rw [h.convolution,Pi.smul_apply,smul_eq_mul] at n
    exact right_ne_zero_of_mul n

namespace FusionSupport
variable (h : P.FusionSupport s)
include h

theorem dual_mem (i : I) : P.dual i ∈ s ↔ i ∈ s :=
  ⟨fun e => P.dual_involutive i ▸ h.dual e,fun e => h.dual e⟩

theorem nonzero : indicator s ≠ 0 := fun e =>
  indicator_ne_zero.mpr h.unit (congrFun e P.unit)

theorem adjoint : P.adjoint (indicator s) = indicator s := by
  ext1 i
  rw [P.adjoint_apply]
  simp [indicator,h.dual_mem,apply_ite star]

theorem convolution {x y : I → ℂ} (hx : Function.support x ⊆ s)
    (hy : Function.support y ⊆ s) : Function.support (P.convolution x y) ⊆ s := by
  intro k n
  obtain ⟨i,j,hi,hj,hk⟩ := P.convolution_ne n
  exact h.product (hx hi) (hy hj) hk

theorem indicator_support :
    supportProj (P.convolution (indicator s) (indicator s)) = indicator s := by
  unfold supportProj
  congr 1
  refine Set.Subset.antisymm
    (h.convolution (support_indicator _).le (support_indicator _).le) ?_
  intro i hi
  exact (P.convolution_ne_iff (indicator_nonneg s) (indicator_nonneg s) i).mpr
    ⟨i,P.unit,indicator_ne_zero.mpr hi,indicator_ne_zero.mpr h.unit,P.kernel_unit_pos _⟩

theorem biprojection (m : P.weights.Multiplicative) : P.Biprojection (indicator s) := by
  refine biprojection_iff.mpr ⟨indicator_projection _,h.nonzero,h.adjoint,?_⟩
  have e : P.size (P.convolution (indicator s) (indicator s)) = P.size (indicator s) := by
    rw [P.size_projection (indicator_projection s),size,h.indicator_support]
  rw [sum_set_eq m (indicator_projection _) (indicator_projection _) e,h.indicator_support]

end FusionSupport

theorem biprojection_iff_support (m : P.weights.Multiplicative) :
    P.Biprojection b ↔ IsStarProjection b ∧ P.FusionSupport (Function.support b) := by
  refine ⟨fun h => ⟨h.projection,h.support⟩,?_⟩
  rintro ⟨hp,h⟩
  exact (supportProj_eq hp) ▸ h.biprojection m

/-- Support and indicator are inverse on biprojections and fusion-closed subsets. -/
def biprojectionEquiv (m : P.weights.Multiplicative) :
    {b // P.Biprojection b} ≃ {s // P.FusionSupport s} where
  toFun b := ⟨_,b.property.support⟩
  invFun s := ⟨_,s.property.biprojection m⟩
  left_inv b := Subtype.ext (supportProj_eq b.property.projection)
  right_inv s := Subtype.ext (support_indicator s.val)

end CatLib.FusionBialgebra
