/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import Mathlib.GroupTheory.PresentedGroup

/-! # The universal group of a grading on a distinguished basis -/

@[expose] public section

namespace CatLib.PositiveBasis

variable {ι A : Type*} [Ring A] (B : PositiveBasis ι A)

/-- For each nonzero coefficient of `k` in `i*j`, impose the relation [k] = [i][j]
on the generators of the grading group (§§3.5–3.6). -/
def degreeRelations : Set (FreeGroup ι) :=
  {r | ∃ i j k, B.coeff i j k ≠ 0 ∧ r = FreeGroup.of k * (FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- Presentation of the group universal for degree maps satisfying the fusion rules.
It also applies to any positive integral basis. -/
abbrev UniversalGradingGroup := PresentedGroup B.degreeRelations

/-- Each basis vector maps to its canonical degree, the corresponding group generator. -/
def universalGrading : B.Grading B.UniversalGradingGroup where
  degree := PresentedGroup.of (rels := B.degreeRelations)
  mul_degree i j k h := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := B.degreeRelations)
      (x := FreeGroup.of k) (y := FreeGroup.of i * FreeGroup.of j) ⟨i, j, k, h, rfl⟩
    simpa only [PresentedGroup.of, map_mul] using e

variable {G : Type*} [Group G]

/-- The homomorphism induced by a grading `d` sends each universal generator to its degree. -/
def Grading.lift (d : B.Grading G) : B.UniversalGradingGroup →* G :=
  PresentedGroup.toGroup (f := d.degree) (by
    rintro _ ⟨i, j, k, h, rfl⟩
    simp [d.mul_degree i j k h])

/-- The universal map agrees with the specified grading on each basis element. -/
@[simp] theorem Grading.lift_degree (d : B.Grading G) (i : ι) :
    d.lift B (B.universalGrading.degree i) = d.degree i := PresentedGroup.toGroup.of _

/-- A homomorphism from the universal grading group is determined by its values on the basis. -/
theorem Grading.lift_unique (d : B.Grading G) (f : B.UniversalGradingGroup →* G)
    (h : ∀ i, f (B.universalGrading.degree i) = d.degree i) : f = d.lift B :=
  PresentedGroup.ext (fun i => (h i).trans (d.lift_degree B i).symm)

/-- For a faithful grading all target degrees occur, so the universal homomorphism is onto. -/
theorem Grading.lift_surjective (d : B.Grading G) (hd : d.IsFaithful) :
    Function.Surjective (d.lift B) := by
  intro g
  obtain ⟨i, rfl⟩ := hd g
  exact ⟨_, d.lift_degree B i⟩

end CatLib.PositiveBasis

namespace CatLib
namespace BasedRingData

open scoped Classical
variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

/-- When the unit is the basis vector `e`, pairing `j` with its dual contains `e` once. -/
theorem coeff_dual_unit {e : ι} (he : B.basis e = 1) (j : ι) :
    B.coeff j (B.dual j) e = 1 := by
  have hdual : B.basis (B.dual e) = 1 := by
    rw [← B.anti_basis, he, map_one, MulOpposite.unop_one]
  unfold PositiveBasis.coeff
  rw [← B.tau_mul_dual, hdual, mul_one, B.tau_mul, B.dual_involutive]
  simp

/-- In a unital based ring a product of two basis elements is nonzero, even in infinite
rank. In `i*(j*j*)`, the unit constituent of `j*j*` contributes one to the coefficient
of `i`, and every other contribution is nonnegative. -/
theorem basis_mul_ne_zero (hu : B.IsUnital) (i j : ι) : B.basis i * B.basis j ≠ 0 := by
  obtain ⟨e, he⟩ := hu
  let x := B.basis j * B.basis (B.dual j)
  let L := (B.basis.coord i).comp (LinearMap.mulLeft ℤ (B.basis i))
  have unitCoeff : B.basis.repr x e = 1 := B.coeff_dual_unit he j
  have unitTerm : L (B.basis e) = 1 := by simp [L, he, Module.Basis.coord_apply]
  have nn (t : ι) : 0 ≤ B.basis.repr x t * L (B.basis t) :=
    mul_nonneg (B.mul_nonneg j (B.dual j) t) (B.mul_nonneg i t i)
  have lower := Finset.single_le_sum (f := fun t => B.basis.repr x t * L (B.basis t))
    (s := (B.basis.repr x).support) (fun t _ => nn t)
    (show e ∈ (B.basis.repr x).support by simp [Finsupp.mem_support_iff, unitCoeff])
  have expand := congrArg L (B.basis.linearCombination_repr x)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at expand
  simp only [map_smul, smul_eq_mul] at expand
  rw [unitCoeff, unitTerm, one_mul, expand] at lower
  intro zero
  have h0 : L x = 0 := by simp [L, x, ← mul_assoc, zero]
  omega

/-- The canonical degree map of a unital based ring hits every element of the presented
group (Corollary 3.6.6). Products stay in its range by positivity, and duals give inverses. -/
theorem universalGrading_faithful (hu : B.IsUnital) : B.universalGrading.IsFaithful B.toPositiveBasis := by
  obtain ⟨e, he⟩ := hu
  let d := B.universalGrading
  have degree_one : d.degree e = 1 := by
    have hh : B.basis e * B.basis e = B.basis e := by rw [he, mul_one]
    have h : B.coeff e e e ≠ 0 := by simp [PositiveBasis.coeff, hh]
    have g := d.mul_degree e e e h
    exact (mul_left_cancel (show d.degree e * d.degree e = d.degree e * 1 by simpa using g.symm))
  let degrees : Subgroup B.UniversalGradingGroup :=
    { carrier := Set.range d.degree
      one_mem' := ⟨e, degree_one⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        have hn := B.basis_mul_ne_zero ⟨e, he⟩ i j
        have hc : ∃ r, B.coeff i j r ≠ 0 := by
          by_contra! h
          apply hn
          apply B.basis.repr.injective
          ext r
          simpa only [map_zero, Finsupp.zero_apply, PositiveBasis.coeff] using h r
        obtain ⟨r, hr⟩ := hc
        exact ⟨r, d.mul_degree i j r hr⟩
      inv_mem' := by
        rintro _ ⟨j, rfl⟩
        have h := d.mul_degree j (B.dual j) e (by rw [B.coeff_dual_unit he]; decide)
        exact ⟨B.dual j, eq_inv_of_mul_eq_one_right (h.symm.trans degree_one)⟩ }
  exact PresentedGroup.generated_by _ degrees (fun i => ⟨i, rfl⟩)

end BasedRingData

end CatLib
