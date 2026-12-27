/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:35:45 +08:00
-/
module

public import CatLib.Modular.UnitaryLift

/-! # Primitive slopes and the vacuum line

A primitive pair is the first column of a gluing matrix. A change of
longitude is right multiplication by a translation, and reversing the
slope also acts through the central involution. Both fix the vacuum line.
-/

@[expose] public section
open Matrix ModularGroup
open scoped MatrixGroups

namespace CatLib.ModularFunctor

/-- Matrices extending the same oriented primitive pair differ by a meridian shear. -/
theorem exists_mul_T_of_first_column {A B : SL(2, ℤ)} (h : ∀ i, B i 0 = A i 0) :
    ∃ n : ℤ, B = A * T ^ n := by
  let M := A⁻¹ * B
  have hcol (i : Fin 2) : M i 0 = (1 : SL(2, ℤ)) i 0 := by
    calc M i 0 = (A⁻¹ * A) i 0 := by
            simp only [M, SpecialLinearGroup.coe_mul, Matrix.mul_apply, h]
         _ = _ := by rw [inv_mul_cancel]
  have h₀ : M 0 0 = 1 := hcol 0
  have h₁ : M 1 0 = 0 := hcol 1
  have h₂ := M.property
  rw [Matrix.det_fin_two, h₀, h₁, mul_zero, sub_zero, one_mul] at h₂
  refine ⟨M 0 1, (inv_mul_eq_iff_eq_mul.mp ?_)⟩
  change M = _
  apply Subtype.ext
  rw [coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, h₂]

/-- The same unoriented slope in two gluing matrices. -/
def SameSlope (A B : SL(2, ℤ)) : Prop :=
  (∀ i, B i 0 = A i 0) ∨ (∀ i, B i 0 = -(A i 0))

end CatLib.ModularFunctor

namespace CatLib.FusionCenter
open CategoryTheory ModularFunctor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ

variable (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)

include hρ

private theorem vacuumColumn_T_zpow (A : SL(2, ℤ)) (n : ℤ) :
    ∃ c : ℂ, ∀ i, (ρ (A * T ^ n)).val i u = c * (ρ A).val i u := by
  obtain ⟨_, y, _, hy, -⟩ := ribbon_linearLift_scalars ℂ r hm ρ hρ
  have ht : IsOfFinOrder (ρ T) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, ribbon_linearLift_order_pos ℂ r hm ρ hρ, pow_orderOf_eq_one _⟩
  obtain ⟨m, em⟩ := ht.mem_powers_iff_mem_zpowers.mpr
    (show ρ T ^ n ∈ Subgroup.zpowers (ρ T) from ⟨n, rfl⟩)
  refine ⟨y ^ m, fun i => ?_⟩
  rw [map_mul, map_zpow, ← em, Units.val_mul, Units.val_pow_eq_pow_val, hy, smul_pow,
    Matrix.diagonal_pow, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal,
    Pi.pow_apply, twistScalar_vacuum_over, inv_one, one_pow, mul_one, smul_eq_mul]

private theorem vacuumColumn_neg (A : SL(2, ℤ)) :
    ∃ c : ℂ, ∀ i, (ρ (-A)).val i u = c * (ρ A).val i u := by
  obtain ⟨x, _, hx, -⟩ := ribbon_linearLift_scalars ℂ r hm ρ hρ
  refine ⟨x ^ 2 * (∑ j, ribbonSimpleDimensionOver ℂ r j ^ 2), fun i => ?_⟩
  rw [show -A = A * S ^ 2 by rw [show S ^ 2 = (-1 : SL(2, ℤ)) by decide, mul_neg, mul_one],
    map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hx, smul_pow, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sq (r.sMatrix ℂ)]
  simp [sMatrix_square_over ℂ r hm, fusionDualClass_unit, mul_comm, mul_left_comm]

/-- The vacuum column depends projectively only on the unoriented slope,
independently of the chosen lift of the modular representation. -/
theorem vacuumColumn_sameSlope (σ : SL(2, ℤ) →* GL L ℂ)
    (hσ : ProjGenLinGroup.mk.comp σ = ribbonProjectiveRepresentationOver ℂ r hm)
    {A B : SL(2, ℤ)} (h : SameSlope A B) :
    ∃ c : ℂ, ∀ i, (σ B).val i u = c * (ρ A).val i u := by
  have e : ProjGenLinGroup.mk (ρ B) = ProjGenLinGroup.mk (σ B) :=
    DFunLike.congr_fun (hρ.trans hσ.symm) B
  obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp e
  have hs : (σ B).val = (z : ℂ) • (ρ B).val := by
    rw [← hz, (scalar_commute z (ρ B)).symm.eq, ← units_smul_eq]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ i, (ρ B).val i u = c * (ρ A).val i u := by
    rcases h with h | h
    · obtain ⟨n, rfl⟩ := exists_mul_T_of_first_column h
      exact vacuumColumn_T_zpow r hm ρ hρ A n
    · obtain ⟨n, rfl⟩ := exists_mul_T_of_first_column (A := -A) (B := B) h
      obtain ⟨c, hc⟩ := vacuumColumn_T_zpow r hm ρ hρ (-A) n
      obtain ⟨d, hd⟩ := vacuumColumn_neg r hm ρ hρ A
      exact ⟨c * d, fun i => by rw [hc, hd, mul_assoc]⟩
  exact ⟨z * c, fun i => by rw [hs, Matrix.smul_apply, smul_eq_mul, hc, mul_assoc]⟩

end CatLib.FusionCenter
