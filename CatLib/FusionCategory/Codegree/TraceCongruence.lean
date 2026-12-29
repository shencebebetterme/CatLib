/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:01:36 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.BraidedRows
public import CatLib.FusionCategory.Center.WeakTransfer
public import CatLib.FusionCategory.Finiteness.IntegralRank
public import CatLib.FusionRing.Table.CasimirSpectrum
public import Mathlib.Algebra.BigOperators.ModEq

/-! # A congruence for the integral Casimir

In a weakly integral category every one-dimensional formal codegree
divides the global dimension. In the commutative case these are all
the eigenvalues of the Casimir. In particular its second and fourth
power traces agree modulo three.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open CharacterProjector InducedUnit Matrix
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The character summand of induction has integral dimension dividing
the total, so the complementary factor is an integer as well. -/
theorem Codegree.exists_nat_of_weaklyIntegral (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (χ : GrothendieckRing C →+* ℂ) :
    ∃ n : ℕ, dualCodegree χ = n ∧ ∃ a : ℕ, fusionGlobalFPDim (C := C) ℂ = (a*n : ℕ) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := BalancedCover.spherical_of_weaklyIntegral C weak
  obtain ⟨b,line⟩ := line_of_character p hs χ
  obtain ⟨m,e⟩ := weak
  have pos : 0 < m := by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).trans_eq e
  have total : fusionGlobalFPDim (C := C) ℂ = m.toNat := by
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  obtain ⟨a,dim,n,mul⟩ := vacuum_fpDim_dvd total b (line.one.trans_ne one_ne_zero)
  refine ⟨n,?_,a,by rw [← mul,total]⟩
  have nz : dualCodegree χ ≠ 0 := fun h => (dualCodegree_positive χ).ne' (congrArg Complex.re h)
  have q := (line.weak_dimension hs ⟨m,e⟩).2
  rw [fpDim_center_underlying,dim,total,mul,Nat.cast_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast] at q
  have positive := fusionFPDim_rep_pos ℂ b
  rw [dim] at positive
  have ha : 0 < a := by exact_mod_cast positive
  exact mul_left_cancel₀ ((Nat.cast_ne_zero (R:=ℂ)).mpr ha.ne') ((eq_div_iff nz).mp q)
end

private theorem trace_intertwine {n : ℕ} (A H : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (hu : IsUnit H) (eq : A * H = H * diagonal d) (m : ℕ) :
    (A ^ m).trace = ∑ i, d i ^ m := by
  have h : A ^ m * H = H * (diagonal d)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_succ,mul_assoc,eq,← mul_assoc,ih,mul_assoc]
  have inv : H * H⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  calc
    _ = (A ^ m * H * H⁻¹).trace := by rw [mul_assoc,inv,mul_one]
    _ = ((diagonal d)^m * H⁻¹ * H).trace := by rw [h,mul_assoc,trace_mul_comm]
    _ = _ := by
      rw [mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),mul_one,
        diagonal_pow]
      simp

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {n : ℕ}

/-- Character columns diagonalize the Casimir in the specified numbering. -/
theorem Codegree.table_basis [Fintype (SimpleClass C)]
    (comm : ∀ x y : GrothendieckRing C, Commute x y)
    (e : Fin n ≃ SimpleClass C) :
    ∃ ψ : Fin n → GrothendieckRing C →+* ℂ,
      let U : Matrix (Fin n) (Fin n) ℂ := fun i j => ψ j (GrothendieckRing.of (e i).rep)
      let A := (categoryTable ℂ e).codegreeMatrix.map (Int.castRingHom ℂ)
      IsUnit U ∧ A * U = U * diagonal (fun i => dualCodegree (ψ i)) := by
  obtain ⟨χ,bij⟩ := rows_of_commute comm
  let ψ (i : Fin n) := χ (e i)
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => ψ i (GrothendieckRing.of (e j).rep)
  have iso : IsUnit H := by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    have h := characterRows_linearIndependent ((simpleBasis ℂ).reindex e.symm) ψ
      (bij.injective.comp e.injective)
    simp only [Module.Basis.reindex_apply,Equiv.symm_symm,simpleBasis_apply] at h
    exact h
  have hu : IsUnit H.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp iso)
  let M := (categoryTable ℂ e).codegreeMatrix
  let A := M.map (Int.castRingHom ℂ)
  have eq : A * H.transpose = H.transpose * diagonal (fun i => dualCodegree (ψ i)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have mult (a b : Fin n) : H j a * H j b = ∑ l, (categoryTable ℂ e a b l : ℂ) * H j l := by
      unfold H
      rw [← map_mul,categoryTable_grothendieck_mul ℂ e,map_sum]
      simp [zsmul_eq_mul]
    have row := congrFun ((categoryTable_laws ℂ e).character_eigen_dual (H j) mult) i
    have f : ∑ a, H j (e.symm (fusionDualClass ℂ (e a))) * H j a = dualCodegree (ψ j) := by
      rw [dualCodegree,← e.sum_comp]
      apply Finset.sum_congr rfl
      intro a _
      unfold H
      rw [e.apply_symm_apply, GrothendieckRing.of_iso (fusionDualClassRepIso ℂ (e a)), mul_comm]
    change (∑ k, A i k * H j k) = H j i * dualCodegree (ψ j)
    exact row.trans (by rw [f,Pi.smul_apply,smul_eq_mul,mul_comm])
  exact ⟨ψ,hu,eq⟩

/-- The power traces of the integral Casimir are simultaneous power sums
of natural numbers whenever the Grothendieck ring is commutative. -/
theorem Codegree.trace_powers_of_commute
    (comm : ∀ x y : GrothendieckRing C, Commute x y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (e : Fin n ≃ SimpleClass C) :
    ∃ d : Fin n → ℕ, ∀ m : ℕ,
      ((categoryTable ℂ e).codegreeMatrix ^ m).trace = ∑ i, (d i : ℤ) ^ m := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨ψ,hu,eq⟩ := table_basis comm e
  choose d hd using fun i => exists_nat_of_weaklyIntegral weak (ψ i)
  let M := (categoryTable ℂ e).codegreeMatrix
  let A := M.map (Int.castRingHom ℂ)
  have value : (fun i => dualCodegree (ψ i)) = fun i => (d i : ℂ) := funext fun i => (hd i).1
  rw [value] at eq
  refine ⟨d,fun m => ?_⟩
  have r := trace_intertwine A _ _ hu eq m
  unfold A at r
  rw [← RingHom.mapMatrix_apply,← map_pow] at r
  apply Int.cast_injective (α:=ℂ)
  simpa [M,Matrix.trace,Int.cast_sum] using r

theorem Codegree.trace_four_mod_three_of_commute
    (comm : ∀ x y : GrothendieckRing C, Commute x y)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (e : Fin n ≃ SimpleClass C) :
    ((categoryTable ℂ e).codegreeMatrix ^ 4).trace % 3 =
      ((categoryTable ℂ e).codegreeMatrix ^ 2).trace % 3 := by
  obtain ⟨d,h⟩ := trace_powers_of_commute comm weak e
  rw [h,h]
  change Int.ModEq 3 _ _
  apply Int.ModEq.sum
  intro i _
  have t : (d i : ℤ) ≡ (d i : ℤ) % 3 [ZMOD 3] := by
    change _ % 3 = _ % 3
    rw [Int.emod_emod]
  refine (t.pow 4).trans (Int.ModEq.trans ?_ (t.pow 2).symm)
  have lo := Int.emod_nonneg (d i : ℤ) (by decide : (3 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos (d i : ℤ) (by decide : (0 : ℤ) < 3)
  interval_cases (d i : ℤ) % 3 <;> decide

end

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {n : ℕ}

theorem Codegree.trace_powers (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (e : Fin n ≃ SimpleClass C) :
    ∃ d : Fin n → ℕ, ∀ m : ℕ,
      ((categoryTable ℂ e).codegreeMatrix ^ m).trace = ∑ i, (d i : ℤ) ^ m :=
  trace_powers_of_commute braided_commute weak e

theorem Codegree.trace_four_mod_three (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (e : Fin n ≃ SimpleClass C) :
    ((categoryTable ℂ e).codegreeMatrix ^ 4).trace % 3 =
      ((categoryTable ℂ e).codegreeMatrix ^ 2).trace % 3 :=
  trace_four_mod_three_of_commute braided_commute weak e

end CatLib
