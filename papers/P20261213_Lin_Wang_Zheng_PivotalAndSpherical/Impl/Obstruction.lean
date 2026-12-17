/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalObstruction

/-! # The charge obstruction

Lin, Wang and Zheng, [*Pivotal and spherical structures on fusion categories*](https://hexagonmath.org/pdf/2612.01691v2),
§1, Corollary 1.2. The paper's `dᴸ` and `dᴿ` correspond respectively to
CatLib's right and left pivotal dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]

/-- The paper's charge `ξⱼ(D)` uses the positive square root of the sum
of the products `dᴸ(X) * dᴿ(X)` over simple objects. -/
theorem charge_eq_mixed_sum (j : PivotalStructure D) :
    letI := SimpleClass.fintype ℂ D
    let w := fun X : SimpleClass D =>
      PivotalSide.right.dim ℂ j X.rep * PivotalSide.left.dim ℂ j X.rep
    let θ := balancedTwistScalar ℂ (pivotalBraidingTwist j)
    pivotalCentralCharge j = (∑ X, w X * θ X) / (Real.sqrt (∑ X, w X).re : ℂ) := by
  let := SimpleClass.fintype ℂ D
  intro w θ
  have weight (X : SimpleClass D) : squaredNormOfIso ℂ (j.iso.app X.rep) = w X :=
    (squaredNorm_pivotal ℂ j X.rep).trans (mul_comm _ _)
  unfold pivotalCentralCharge pivotalGaussSum categoricalDimOfIso
  simp only [weight, θ]

/-- Corollary 1.2. If all pivotal charges of `D` differ from one, every
fusion category with braided center equivalent to `D` has no pivot. -/
theorem corollary_1_2 {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : ∀ j : PivotalStructure D, pivotalCentralCharge j ≠ 1)
    (E : letI := reverseBraiding (Center C)
         LinearBraidedEquivalence ℂ (Center C) D) :
    ¬ AdmitsPivotalStructure C :=
  fun ⟨p⟩ => (no_pivot_of_reverse_center_charge E h).false p

end CatLib.LinWangZheng
