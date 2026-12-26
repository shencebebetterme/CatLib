/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Grading.UniversalGrading

/-! # Products of supports and Frobenius reciprocity in based rings -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CatLib
namespace PositiveBasis
variable {ι A : Type*} [Ring A] (B : PositiveBasis ι A)

/-- The basis element indexed by `k` occurs in the product of `i` and `j`. -/
abbrev Occurs (i j k : ι) := B.coeff i j k ≠ 0

private theorem positive_sum_iff {s : Finset ι} {f : ι → ℤ} (h : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  constructor
  · contrapose!
    exact sum_eq_zero
  · rintro ⟨i, hi, hf⟩
    exact (sum_pos' (fun i _ => h i) ⟨i, hi, lt_of_le_of_ne (h i) (Ne.symm hf)⟩).ne'

/-- Associativity at the level of constituents, without a finite-rank assumption. -/
theorem occurs_assoc (a b c k : ι) :
    (∃ t, B.Occurs a b t ∧ B.Occurs t c k) ↔ ∃ t, B.Occurs b c t ∧ B.Occurs a t k := by
  let L := (B.basis.coord k).comp (LinearMap.mulRight ℤ (B.basis c))
  let R := (B.basis.coord k).comp (LinearMap.mulLeft ℤ (B.basis a))
  have lhs := congrArg L (B.basis.linearCombination_repr (B.basis a * B.basis b))
  have rhs := congrArg R (B.basis.linearCombination_repr (B.basis b * B.basis c))
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul] at lhs rhs
  have assoc : L (B.basis a * B.basis b) = R (B.basis b * B.basis c) := by
    change B.basis.coord k ((_ * _) * _) = B.basis.coord k (_ * (_ * _))
    rw [mul_assoc]
  rw [← lhs, ← rhs] at assoc
  have le (t : ι) : 0 ≤ (B.basis.repr (B.basis a * B.basis b) t) * L (B.basis t) :=
    _root_.mul_nonneg (B.mul_nonneg a b t) (B.mul_nonneg t c k)
  have re (t : ι) : 0 ≤ (B.basis.repr (B.basis b * B.basis c) t) * R (B.basis t) :=
    _root_.mul_nonneg (B.mul_nonneg b c t) (B.mul_nonneg a t k)
  have iff := (positive_sum_iff le).symm.trans ((not_congr assoc.congr_left).trans (positive_sum_iff re))
  simpa only [Finsupp.mem_support_iff, mul_ne_zero_iff, and_self_left, L, R,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply,
    Occurs, coeff] using iff

end PositiveBasis

namespace BasedRingData
variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

/-- The underlying integral linear map of the anti-isomorphism. -/
noncomputable def dualLinearMap : A →ₗ[ℤ] A :=
  (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp B.anti.toAddMonoidHom).toIntLinearMap

@[simp] theorem dualLinearMap_basis (i : ι) :
    B.dualLinearMap (B.basis i) = B.basis (B.dual i) := B.anti_basis i

@[simp] theorem dualLinearMap_one : B.dualLinearMap 1 = 1 := by
  change (B.anti 1).unop = 1
  rw [map_one, MulOpposite.unop_one]

theorem dualLinearMap_mul (x y : A) :
    B.dualLinearMap (x * y) = B.dualLinearMap y * B.dualLinearMap x := by
  change (B.anti (x * y)).unop = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

/-- Taking the dual transports every coefficient along the basis involution. -/
theorem repr_anti (x : A) (i : ι) :
    B.basis.repr (B.anti x).unop (B.dual i) = B.basis.repr x i := by
  have eq : (B.basis.coord (B.dual i)).comp B.dualLinearMap = B.basis.coord i := B.basis.ext fun j => by
    change B.basis.repr (B.anti (B.basis j)).unop (B.dual i) = B.basis.repr (B.basis j) i
    simp [B.anti_basis, Finsupp.single_apply, B.dual.injective.eq_iff]
  exact DFunLike.congr_fun eq x

/-- Duality reverses both factors of a constituent. -/
theorem coeff_dual (i j k : ι) :
    B.coeff (B.dual j) (B.dual i) (B.dual k) = B.coeff i j k := by
  have eq := B.repr_anti (B.basis i * B.basis j) k
  rw [map_mul, MulOpposite.unop_mul, B.anti_basis, B.anti_basis] at eq
  exact eq

/-- Frobenius reciprocity, moving the right factor to the other side. -/
theorem coeff_right_dual (i j k : ι) : B.coeff i j k = B.coeff k (B.dual j) i := by
  have eq := B.coeff_cyclic i j (B.dual k)
  rw [B.dual_involutive] at eq
  have d := B.coeff_dual j (B.dual k) (B.dual i)
  rw [B.dual_involutive k, B.dual_involutive i] at d
  exact eq.trans d.symm

/-- Frobenius reciprocity, moving the left factor to the other side. -/
theorem coeff_left_dual (i j k : ι) : B.coeff i j k = B.coeff (B.dual i) k j := by
  have d := B.coeff_dual i j k
  have r := B.coeff_right_dual (B.dual j) (B.dual i) (B.dual k)
  rw [B.dual_involutive] at r
  have t := B.coeff_dual (B.dual i) k j
  rw [B.dual_involutive i] at t
  exact d.symm.trans (r.trans t)

/-- Duality reverses both factors of a constituent. -/
theorem occurs_dual (i j k : ι) :
    B.Occurs (B.dual j) (B.dual i) (B.dual k) ↔ B.Occurs i j k :=
  not_congr (B.coeff_dual i j k).congr_left

theorem occurs_right_dual (i j k : ι) : B.Occurs i j k ↔ B.Occurs k (B.dual j) i :=
  not_congr (B.coeff_right_dual i j k).congr_left

theorem occurs_left_dual (i j k : ι) : B.Occurs i j k ↔ B.Occurs (B.dual i) k j :=
  not_congr (B.coeff_left_dual i j k).congr_left

end BasedRingData
end CatLib
