/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:22:46 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModularDescent
public import CatLib.Modular.CongruenceGeneratorTest
public import CatLib.Modular.CongruenceLevelTwo

/-! # Translation periods and congruence levels of the center representation -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix ModularGroup CongruenceProjection
open scoped MatrixGroups
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "N" => ribbonTwistLevel r

/-- The powers of the translation in the kernel are precisely the
multiples of the twist level. -/
theorem center_translation_mem_ker_iff (m : ℕ) : T^m ∈ (ρ).ker ↔ N ∣ m := by
  have Tinv : ρ T * ribbonTwistOperator r = 1 := by
    ext w j
    change ρ T (ribbonTwistOperator r w) j = w j
    have image := (exists_center_modular_representation p hs r ht).choose_spec.2 (ribbonTwistOperator r w) j
    change ρ T (ribbonTwistOperator r w) j = _ at image
    refine image.trans ?_
    change (twistScalar ℂ r j)⁻¹ * (twistScalar ℂ r j * w j) = _
    exact inv_mul_cancel_left₀ (twistScalar_isOfFinOrder ℂ r j (Vafa.simpleTwist_isOfFinOrder ℂ r j)).isUnit.ne_zero _
  rw [MonoidHom.mem_ker,map_pow,show ρ T = (ribbonTwistOperator r)⁻¹ from eq_inv_of_mul_eq_one_left Tinv,
    inv_pow,inv_eq_one,ribbonTwistOperator_pow_eq_one_iff]

/-- If the actual center representation is trivial on Γ(m), its twist
level necessarily divides m. -/
theorem center_level_dvd_of_gamma_le_ker {m : ℕ} (kernel : CongruenceSubgroup.Gamma m ≤ (ρ).ker) : N ∣ m := by
  apply (center_translation_mem_ker_iff p hs r ht m).mp
  apply kernel
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (m : ℤ) (m : ℤ) (dvd_refl _)

/-- At twist level one the whole modular group acts trivially. -/
theorem centerCongruenceKernel_of_level_one (level : N = 1) : CenterCongruenceKernel p hs r ht := by
  change CongruenceSubgroup.Gamma N ≤ (ρ).ker
  rw [level]
  apply gamma_one_le_ker_of_translation
  have t := (center_translation_mem_ker_iff p hs r ht 1).mpr (by rw [level])
  simpa only [MonoidHom.mem_ker,pow_one] using t

/-- At twist level two the full principal congruence inclusion follows
from the presentation of SL₂(ℤ) and the categorical translation period. -/
theorem centerCongruenceKernel_of_level_two (level : N = 2) : CenterCongruenceKernel p hs r ht := by
  change CongruenceSubgroup.Gamma N ≤ (ρ).ker
  rw [level]
  apply gamma_two_le_ker_of_translation_sq
  have period := (center_translation_mem_ker_iff p hs r ht 2).mpr (by rw [level])
  simpa only [MonoidHom.mem_ker,pow_two,map_mul] using period

end CatLib.FusionCenter
