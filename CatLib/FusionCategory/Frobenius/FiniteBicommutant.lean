/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:02:37 +08:00
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Bilinear

/-! # Finite group bicommutant

Average a linear projection to the span of the group matrices. Every
input-column to output-column block of the resulting map commutes with the
group. Hence left multiplication by a bicommutant element commutes with
the projection, and applying it at the identity proves membership.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FiniteBicommutant
open Finset
set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
local notation "Mat" => Matrix J J K

private def block (F : Mat →ₗ[K] Mat) (j l : J) : Mat :=
  Matrix.of fun i k => F (Matrix.single k j 1) i l

private theorem mul_column (A : Mat) (k j : J) :
    A * Matrix.single k j 1 = ∑ r, A r k • Matrix.single r j (1 : K) := by
  ext i l
  by_cases h : l = j
  · subst l
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_single_apply_same]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Ne.symm h]

private theorem block_commute (F : Mat →ₗ[K] Mat) (A : Mat) (j l : J) :
    A * block F j l = block F j l * A ↔
      ∀ k i, (A * F (Matrix.single k j 1)) i l = F (A * Matrix.single k j 1) i l := by
  rw [← Matrix.ext_iff, forall_comm]
  simp only [block, mul_column, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, mul_comm]

variable {G : Type*} [Group G] [Fintype G] (ρ : G →* Matrix J J K)

omit [Fintype G] in
private theorem stable (g : G) {A : Mat} (ha : A ∈ Submodule.span K (Set.range ρ)) :
    ρ g * A ∈ Submodule.span K (Set.range ρ) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact Submodule.subset_span ⟨g * h, map_mul _ _ _⟩
  | zero => simp
  | add _ _ _ _ ih ik => rw [mul_add]; exact Submodule.add_mem _ ih ik
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private def average (P : Mat →ₗ[K] Mat) : Mat →ₗ[K] Mat :=
  ∑ g : G, (LinearMap.mulLeft K (ρ g)).comp (P.comp (LinearMap.mulLeft K (ρ g⁻¹)))

private theorem average_apply (P : Mat →ₗ[K] Mat) (X : Mat) :
    average ρ P X = ∑ g, ρ g * P (ρ g⁻¹ * X) := by
  simp [average, LinearMap.sum_apply]

private theorem intertwine (P : Mat →ₗ[K] Mat) (g : G) (X : Mat) :
    ρ g * average ρ P X = average ρ P (ρ g * X) := by
  rw [average_apply, average_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, ← mul_assoc, ← map_mul, inv_mul_cancel_right]

/-- Finite-dimensional matrix form of the double centralizer theorem
for the image of a finite group in characteristic zero. -/
theorem mem_span [CharZero K] (A : Mat)
    (h : ∀ B : Mat, (∀ g, ρ g * B = B * ρ g) → A * B = B * A) :
    A ∈ Submodule.span K (Set.range ρ) := by
  let U := Submodule.span K (Set.range ρ)
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let P := U.subtype.comp p
  have hP (g : G) : P (ρ g) = ρ g := by
    let y : U := ⟨ρ g, Submodule.subset_span ⟨g, rfl⟩⟩
    exact congrArg U.subtype (DFunLike.congr_fun hp y)
  let F := average ρ P
  have hf (j l : J) : A * block F j l = block F j l * A := by
    apply h
    intro g
    exact (block_commute _ _ _ _).mpr fun k i => by rw [show F = average ρ P from rfl, intertwine]
  have hc (j : J) : A * F (Matrix.single j j 1) = F (A * Matrix.single j j 1) :=
    Matrix.ext fun i l => (block_commute _ _ j l).mp (hf j l) j i
  have eq : A * F 1 = F A := by
    have e := congrArg (fun f : J → Mat => ∑ j, f j) (funext hc)
    simpa only [← Finset.mul_sum, ← map_sum, Matrix.sum_single_one, mul_one] using e
  have h1 : F 1 = (Fintype.card G : K) • (1 : Mat) := by
    simp only [F, average_apply, mul_one, hP, ← map_mul, mul_inv_cancel, map_one,
      sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have hmem : F A ∈ U := by
    rw [show F = average ρ P from rfl, average_apply]
    exact U.sum_mem fun g _ => stable ρ g (p _).property
  rw [← eq, h1, mul_smul_comm, mul_one] at hmem
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [hn] using U.smul_mem (Fintype.card G : K)⁻¹ hmem

end CatLib.Frobenius.FiniteBicommutant
