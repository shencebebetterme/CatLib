/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:05:11 +08:00
-/
module

public import CatLib.Modular.ThetaGroup
public import CatLib.FusionCategory.Fermionic.Unitary
public import CatLib.FusionCategory.Fermionic.Duality

/-! # The linear theta action on fermion orbits -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate Matrix MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "t" => twistScalar ℂ r
variable (B : Sector r)


theorem normalized_symm : B.normalizedᵀ = B.normalized := by
  ext i j
  exact congrArg (· / B.scale) (r.sMatrix_comm ℂ j.val i.val)

/-- The square acts by duality on the orbits. -/
theorem charge (i j : B.Label) :
    (B.normalized ^ 2) i j = (if i.val = fusionDualClass ℂ j.val then 1 else 0) +
      (if B.flip i.val = fusionDualClass ℂ j.val then 1 else 0) := by
  rw [sq,Matrix.mul_apply]
  change ∑ a : B.Label, S i.val a.val / B.scale * (S a.val j.val / B.scale) = _
  have e (a : L) : S a j.val = conj (S (fusionDualClass ℂ j.val) a) := by
    rw [sMatrix_dual_left,starRingEnd_self_apply,r.sMatrix_comm ℂ]
  simp_rw [e,div_mul_div_comm]
  rw [← Finset.sum_div,← sq,div_eq_iff (pow_ne_zero 2 B.scale_ne)]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← B.doubled (fun a => S i.val a * conj (S (fusionDualClass ℂ j.val) a))
    (by intro a; simp [B.right]),B.orthogonal,B.scale_sq]
  split_ifs <;> ring

theorem fourth : B.normalized ^ 4 = 1 := by
  have e : (B.normalized ^ 2)ᴴ = B.normalized ^ 2 := by
    ext i j
    have sym := congrArg (fun M : Matrix B.Label B.Label ℂ => M i j)
      (show (B.normalized ^ 2)ᵀ = B.normalized ^ 2 by rw [Matrix.transpose_pow,B.normalized_symm])
    rw [Matrix.conjTranspose_apply,show (B.normalized ^ 2) j i = _ from sym,B.charge]
    simp
  rw [show 4 = 2 + 2 from rfl,pow_add]
  conv_lhs => rhs; rw [← e,Matrix.conjTranspose_pow]
  rw [sq,sq,mul_assoc,← mul_assoc B.normalized B.normalizedᴴ,B.unitary,one_mul,B.unitary]

def squaredTwist : Matrix B.Label B.Label ℂ :=
  Matrix.diagonal (fun i => t i.val ^ 2)

theorem commute : Commute (B.normalized ^ 2) B.squaredTwist := by
  unfold Commute SemiconjBy
  ext i j
  rw [squaredTwist,Matrix.mul_diagonal,Matrix.diagonal_mul,B.charge]
  by_cases a : i.val = fusionDualClass ℂ j.val
  · rw [a,ribbonTwist_dual,mul_comm]
  by_cases b : B.flip i.val = fusionDualClass ℂ j.val
  · rw [← B.twist_sq i.val,b,ribbonTwist_dual,mul_comm]
  simp [a,b]

def inversion : GL B.Label ℂ :=
  ⟨B.normalized,B.normalized^3,by rw [← pow_succ',B.fourth],by rw [← pow_succ,B.fourth]⟩

def translation : GL B.Label ℂ :=
  have ne (i : B.Label) : t i.val ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by
    simpa [h] using ribbonTwist_norm_one r i.val)
  ⟨B.squaredTwist, Matrix.diagonal (fun i : B.Label => (t i.val ^ 2)⁻¹),
    by simp [squaredTwist,Matrix.diagonal_mul_diagonal,ne],
    by simp [squaredTwist,Matrix.diagonal_mul_diagonal,ne]⟩

/-- Bruillard et al., Theorem 2.7, representation assertion. The
normalization gives a linear lift on the subgroup of SL₂(ℤ). -/
theorem theta :
    ∃ ρ : ThetaGroup.theta →* GL B.Label ℂ,
      (ρ ThetaGroup.inversion).val = B.normalized ∧
      (ρ ThetaGroup.shift).val = B.squaredTwist := by
  obtain ⟨ρ,s,u⟩ := ThetaGroup.exists_hom B.inversion B.translation
    (Units.ext B.fourth) (Units.ext B.commute)
  exact ⟨ρ,by rw [s]; rfl,by rw [u]; rfl⟩

end CatLib.Fermionic.Sector