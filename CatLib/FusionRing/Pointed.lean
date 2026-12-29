/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:29:52 +08:00
-/
module

public import CatLib.FusionRing.FusionSupport
public import CatLib.FusionRing.BasedRingPowers

/-! # Invertible labels of a based ring

Multiplication by a basis unit with inverse its dual permutes the basis.
For a unital based ring pointedness can be checked by the central
average of the unit, without computing a dimension character.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Finset

variable {I R : Type*} [Ring R] (B : BasedRingData I R)

/-- The dual label is an inverse for each basis vector. -/
def IsPointed : Prop := ∀ i, B.basis (B.dual i) * B.basis i = 1

variable [Fintype I]

/-- Multiplication by a label with inverse its dual preserves the basis.
Frobenius reciprocity makes the sum of the squared multiplicities one. -/
theorem basis_mul_of_dual_inverse (i j : I)
    (h : B.basis (B.dual i) * B.basis i = 1) :
    ∃ k, B.basis i * B.basis j = B.basis k := by
  classical
  have hs : ∑ k, B.coeff i j k ^ 2 = 1 := by
    have e : B.basis (B.dual i) * (B.basis i * B.basis j) = B.basis j := by
      rw [← mul_assoc, h, one_mul]
    rw [← B.sum_coeff_smul i j, Finset.mul_sum] at e
    have m := congrArg (B.basis.coord j) e
    simp only [mul_smul_comm, map_sum, map_zsmul, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at m
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) m
    rw [pow_two, B.coeff_left_dual i j k]
    rfl
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hn (l : I) : 0 ≤ B.coeff i j l := B.mul_nonneg i j l
  have pos : 0 < B.coeff i j k ^ 2 := lt_of_le_of_ne (sq_nonneg _) hk.symm
  rw [← add_sum_erase _ _ (mem_univ k)] at hs
  have he : 0 ≤ ∑ l ∈ univ.erase k, B.coeff i j l ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have one : B.coeff i j k = 1 := by nlinarith [hn k]
  have zero : ∑ l ∈ univ.erase k, B.coeff i j l ^ 2 = 0 := by
    simpa only [one, one_pow, add_eq_left] using hs
  refine ⟨k, ?_⟩
  rw [← B.sum_coeff_smul, sum_eq_single_of_mem k (mem_univ k), one, one_smul]
  intro l hl hlk
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero l
    (mem_erase.mpr ⟨hlk,hl⟩)
  rw [sq_eq_zero_iff.mp hz, zero_smul]

/-- The central average of the unit is the rank times the unit exactly
when all labels are invertible. -/
theorem isPointed_iff_centralAverage {u : I} (hu : B.basis u = 1) :
    B.IsPointed ↔ B.centralAverage 1 = (Fintype.card I : R) := by
  classical
  constructor
  · intro hp
    have h (i : I) : B.basis i * B.basis (B.dual i) = 1 := by
      simpa only [B.dual_involutive i] using hp (B.dual i)
    simp [centralAverage, h]
  · intro h i
    apply B.basis.repr.injective
    ext k
    by_cases hk : k = u
    · subst k
      change B.basis.coord u _ = B.basis.coord u _
      rw [← B.tau_eq_unit_coord hu, B.tau_mul, ← hu]
      simp [B.tau_eq_unit_coord hu]
    have hz : B.basis.coord k 1 = 0 := by
      rw [← hu, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hk]
    have hs : ∑ j, B.coeff j (B.dual j) k = 0 := by
      have eq := congrArg (B.basis.coord k) h
      rw [centralAverage, map_sum, ← nsmul_one, map_nsmul, hz, smul_zero] at eq
      simpa only [mul_one, PositiveBasis.coeff, Module.Basis.coord_apply] using eq
    have nz (j : I) (_ : j ∈ univ) : 0 ≤ B.coeff j (B.dual j) k := B.mul_nonneg _ _ _
    have eq := (sum_eq_zero_iff_of_nonneg nz).mp hs (B.dual i) (mem_univ _)
    rw [B.dual_involutive] at eq
    exact eq.trans hz.symm

namespace IsPointed
variable {B} {u : I} (hp : B.IsPointed) (hu : B.basis u = 1)

/-- Multiplication of two labels recovered from the integral structure constants. -/
def product (i j : I) : I :=
  (B.basis_mul_of_dual_inverse i j (hp i)).choose

theorem basis_product (i j : I) :
    B.basis (hp.product i j) = B.basis i * B.basis j :=
  (B.basis_mul_of_dual_inverse i j (hp i)).choose_spec.symm

/-- The group structure on the original set of simple labels, with
inverse given by the existing based-ring duality. -/
@[instance_reducible] def labelGroup : Group I where
  one := u
  mul := hp.product
  inv := B.dual
  one_mul i := B.basis.injective <| by
    change B.basis (hp.product u i) = _
    rw [hp.basis_product, hu, one_mul]
  mul_one i := B.basis.injective <| by
    change B.basis (hp.product i u) = _
    rw [hp.basis_product, hu, mul_one]
  mul_assoc i j k := B.basis.injective <| by
    change B.basis (hp.product (hp.product i j) k) = B.basis (hp.product i (hp.product j k))
    simp only [hp.basis_product, mul_assoc]
  inv_mul_cancel i := B.basis.injective <| by
    change B.basis (hp.product (B.dual i) i) = B.basis u
    rw [hp.basis_product, hp i, hu]

/-- For a commutative fusion ring the recovered group is abelian. -/
@[instance_reducible] def labelCommGroup {R : Type*} [CommRing R]
    {B : BasedRingData I R} (hp : B.IsPointed) (hu : B.basis u = 1) : CommGroup I where
  toGroup := hp.labelGroup hu
  mul_comm i j := B.basis.injective <| by
    change B.basis (hp.product i j) = B.basis (hp.product j i)
    rw [hp.basis_product, hp.basis_product, mul_comm]

end IsPointed

end CatLib.BasedRingData
