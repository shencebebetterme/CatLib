/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:34:25 +08:00
-/
module

public import CatLib.Modular.LinearLift
public import CatLib.Modular.FormalCodegree
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # Unitarity of all complex lifts of the modular representation

A scalar multiple of a unitary matrix that has finite order is itself
unitary. The lifted generators have finite order, so the argument does
not require a choice of anomaly or of rank.
-/

@[expose] public section
open Matrix ModularGroup
open scoped MatrixGroups ComplexConjugate

namespace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication by a scalar preserves unitarity precisely for a phase. -/
theorem smul_mem_unitaryGroup_iff [Nonempty ι] {A : Matrix ι ι ℂ}
    (h : A ∈ unitaryGroup ι ℂ) (z : ℂ) : z • A ∈ unitaryGroup ι ℂ ↔ ‖z‖ = 1 := by
  rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, mem_unitaryGroup_iff.mp h,
    smul_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hs := congrArg (fun M : Matrix ι ι ℂ => M i i) he
    simp only [smul_apply, smul_eq_mul, one_apply_eq, mul_one] at hs
    have hs' : ‖z‖ ^ 2 = 1 := by exact_mod_cast hs
    nlinarith [norm_nonneg z]
  · intro he
    simp [he]

/-- Every finite-order scalar multiple of a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup_of_pow [Nonempty ι] {A : Matrix ι ι ℂ}
    (h : A ∈ unitaryGroup ι ℂ) {z : ℂ} {n : ℕ} (hn : 0 < n) (hp : (z • A) ^ n = 1) :
    z • A ∈ unitaryGroup ι ℂ := by
  rw [smul_pow] at hp
  have hpow : z ^ n • A ^ n ∈ unitaryGroup ι ℂ := hp.symm ▸ (unitaryGroup ι ℂ).one_mem
  rw [smul_mem_unitaryGroup_iff ((unitaryGroup ι ℂ).pow_mem h n), norm_pow] at hpow
  exact (smul_mem_unitaryGroup_iff h z).mpr
    ((pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp (hpow.trans (one_pow n).symm))

/-- It suffices to check unitarity at the two standard generators. -/
theorem sl2z_mem_unitaryGroup (ρ : SL(2, ℤ) →* GL ι ℂ)
    (hS : (ρ S).val ∈ unitaryGroup ι ℂ) (hT : (ρ T).val ∈ unitaryGroup ι ℂ)
    (g : SL(2, ℤ)) : (ρ g).val ∈ unitaryGroup ι ℂ := by
  let E : unitaryGroup ι ℂ →* GL ι ℂ := Unitary.toUnits
  have h : ⊤ ≤ E.range.comap ρ := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro a (rfl | ha)
    · exact ⟨⟨_, hS⟩, Units.ext rfl⟩
    · obtain rfl : a = T := Set.mem_singleton_iff.mp ha
      exact ⟨⟨_, hT⟩, Units.ext rfl⟩
  obtain ⟨V, hv⟩ := h (Subgroup.mem_top g)
  rw [← hv]
  exact V.property

end Matrix

namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) ℂ)
    (hρ : ProjGenLinGroup.mk.comp ρ = ribbonProjectiveRepresentationOver ℂ r hm)

include hρ in
/-- Every linear lift acts unitarily in the simple-label basis. -/
theorem ribbon_linearLift_unitary (g : SL(2, ℤ)) :
    (ρ g).val ∈ unitaryGroup (SimpleClass C) ℂ := by
  have : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  obtain ⟨x, y, hx, hy, -⟩ := ribbon_linearLift_scalars ℂ r hm ρ hρ
  apply sl2z_mem_unitaryGroup ρ _ _ g
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      (∑ i, ribbonSimpleDimension r i ^ 2) (show (0 : ℕ) < 2 by decide)
    have hn : z ≠ 0 := fun he => ribbonGlobalDimension_ne_zero_over ℂ r hm
      (by rw [← show z ^ 2 = _ from hz, he]; norm_num)
    have hu : z⁻¹ • r.sMatrix ℂ ∈ unitaryGroup _ ℂ :=
      mem_unitaryGroup_iff.mpr (normalized_modular_unitary r hm hz).1
    have hS : (ρ S).val = (x * z) • (z⁻¹ • r.sMatrix ℂ) := by
      rw [smul_smul, mul_inv_cancel_right₀ hn, hx]
    rw [hS]
    refine smul_mem_unitaryGroup_of_pow hu (show 0 < (4 : ℕ) by decide) ?_
    rw [← hS, ← Units.val_pow_eq_pow_val, (ModularGroupPresentation.map_relations ρ).2]
    rfl
  · rw [hy]
    have hu := ModularData.diagonal_mem_unitaryGroup
      (θ := fun i => (twistScalar ℂ r i)⁻¹) (fun i => by simp [ribbonTwist_norm_one r i])
    refine smul_mem_unitaryGroup_of_pow hu (ribbon_linearLift_order_pos ℂ r hm ρ hρ) ?_
    rw [← hy, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    rfl

end CatLib.FusionCenter
