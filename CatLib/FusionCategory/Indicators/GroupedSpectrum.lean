/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:41:41 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GroupedRotation
public import CatLib.FusionCategory.Indicators.GaloisTrace
public import CatLib.FusionCategory.Frobenius.LocalChainComparison
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Common spectrum for all factorizations of an indicator degree -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem invariant_degree_dual (Y : C) :
    Module.finrank ℂ (𝟙_ C ⟶ Y) = Module.finrank ℂ (𝟙_ C ⟶ (Yᘁ : C)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact (simple_hom_finrank_swap ℂ (𝟙_ C) Y).trans
    ((Linear.homCongr ℂ (λ_ Y).symm (Iso.refl _)) ≪≫ₗ
      tensorRightHomLinearEquiv ℂ (𝟙_ C) Y (Yᘁ : C) (𝟙_ C) ≪≫ₗ
      Linear.homCongr ℂ (Iso.refl _) (λ_ _)).finrank_eq

/-- The indicator of a power of `X` in complementary degree is a power sum
in the same roots of unity for every factorization of `n`. -/
theorem grouped_rotation_spectrum (p : PivotalStructure C) (X : C) (n : ℕ) (hn : 0 < n) :
    ∃ z : Fin (Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject X n)) → ℂ,
      (∀ i, z i ^ n = 1) ∧ ∀ b d : ℕ, b*(d+1) = n →
      ∑ i, z i ^ b = LinearMap.trace ℂ _
        (cyclicRotationLinear ℂ p ((tensorPowerObject X b)ᘁ : C) d) := by
  cases n with
  | zero => omega
  | succ n =>
    have dim := (invariant_degree_dual (tensorPowerObject X (n+1))).trans
      (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (Frobenius.LocalChain.powerDual X (n+1))).finrank_eq
    let E := finCongr dim
    obtain ⟨z,root,tr⟩ := finite_order_trace_spectrum (cyclicRotationLinear ℂ p (Xᘁ : C) n)
      (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ _)
    refine ⟨fun i => z (E i),fun i => root (E i),fun b d eq => ?_⟩
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at eq
    exact (E.sum_comp fun i => z i ^ b).trans ((tr b).symm.trans
      (cyclicRotationLinear_trace_pow_groups p (Frobenius.LocalChain.powerDual X b) d n hb eq))

end CatLib
