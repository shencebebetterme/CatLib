/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.OddMultiplicity
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Rules

/-! # Low-degree indicator constraints on the exceptional ring

The simple labels 1, 2, 5 and 6 all occur with odd multiplicity in a
self-dual tensor square. The third indicator for label 1 is the eigenvalue
of rotation on a one-dimensional space.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux

open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction HeckeCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid fusionCategory_center

private theorem trace_pow_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (f : Module.End ℂ V) (n : ℕ) (h : f ^ n = 1)
    (d : Module.finrank ℂ V = 1) : LinearMap.trace ℂ V f ^ n = 1 := by
  have hd : Module.finrank ℂ (Module.End ℂ V) = 1 := by
    change Module.finrank ℂ (V →ₗ[ℂ] V) = 1
    rw [Module.finrank_linearMap, d, one_mul]
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ V)
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Module.End ℂ V) one_ne_zero).mp hd f
  simpa [smul_pow, LinearMap.trace_one, d] using congrArg (LinearMap.trace ℂ V) h

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem cubic (p : PivotalStructure C) {X : C} (d : X ≅ Xᘁ)
    (dim : Module.finrank ℂ (X ⟶ X ⊗ X) = 1) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Xᘁ : C) 2) ^ 3 = 1 := by
  refine trace_pow_one _ _ (cyclicRotationLinear_pow ℂ p
    (Iso.ext (pivotal_unit_component p)) (Xᘁ : C) 2) ?_
  let q : tensorPowerObject (Xᘁ : C) 2 ≅ X ⊗ X :=
    d.symm ⊗ᵢ ((ρ_ _) ≪≫ d.symm)
  exact (tensorLeftHomLinearEquiv ℂ (𝟙_ C) (Xᘁ : C) ((Xᘁ : C)ᘁ : C) _).symm.finrank_eq.trans
    ((Linear.homCongr ℂ ((ρ_ _) ≪≫ (p.iso.app X).symm) q).finrank_eq.trans dim)

variable (p : PivotalStructure C) (hs : p.IsSpherical) (e : Fin 7 ≃ SimpleClass C)
    (unit : e 0 = fusionUnitClass ℂ) (rules : categoryTable ℂ e = Exceptional.based)

section Labels
include unit rules

private def selfDual (j : Fin 7) (h : Exceptional.dual j = j) :
    (e j).rep ≅ (e j).repᘁ := by
  have d : (fusionDualClass ℂ (e j)).rep ≅ ((e j).repᘁ : C) :=
    @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
  rw [Exceptional.based_dual rules unit, h] at d
  exact d

theorem signs (j : Fin 7) :
    secondIndicator p (e j).rep = ![1,1,1,0,0,1,1] j := by
  have pos (i k : Fin 7) (hi : Exceptional.dual i = i) (hk : Exceptional.dual k = k)
      (odd : Odd (Exceptional.based i i k)) : secondIndicator p (e k).rep = 1 := by
    rw [← rules] at odd
    exact secondIndicator_of_odd_square p (selfDual e unit rules i hi) (selfDual e unit rules k hk) odd
  have zero (k : Fin 7) (ne : Exceptional.dual k ≠ k) : secondIndicator p (e k).rep = 0 := by
    apply secondIndicator_of_not_selfDual
    rintro ⟨f⟩
    have d : (fusionDualClass ℂ (e k)).rep ≅ ((e k).repᘁ : C) :=
      @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
    rw [Exceptional.based_dual rules unit] at d
    exact ne (e.injective (by simpa using SimpleClass.of_eq_iff.mpr ⟨d ≪≫ f.symm⟩))
  fin_cases j
  · exact pos 0 0 rfl rfl ⟨0,rfl⟩
  · exact pos 1 1 rfl rfl ⟨0,rfl⟩
  · exact pos 2 2 rfl rfl ⟨0,rfl⟩
  · exact zero 3 (by decide)
  · exact zero 4 (by decide)
  · exact pos 6 5 rfl rfl ⟨4,rfl⟩
  · exact pos 6 6 rfl rfl ⟨9,rfl⟩

end Labels

variable [Fintype (SimpleClass (Center C))]
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ R

/-- Normalizing the twist moment by the global dimension. -/
theorem normalized (i : SimpleClass C) (n : ℕ) (z : ℂ)
    (eq : let := SimpleClass.fintype ℂ C
          ∑ b : SimpleClass (Center C), (coeff b i : ℂ) * T b ^ n *
            ribbonTrace ℂ R b.rep (𝟙 _) = (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) * z) :
    ∑ b : SimpleClass (Center C), sphericalS p hs u b * (coeff b i : ℂ) * T b ^ n = z := by
  let := SimpleClass.fintype ℂ C
  have nz := sphericalGlobalDimension_ne_zero p hs
  apply mul_left_cancel₀ nz
  rw [← eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold sphericalS centerNormalizedS
  rw [Matrix.of_apply, ModularDimension.sMatrix_vacuum]
  field_simp

theorem moment (i : SimpleClass C) (n : ℕ) :
    ∑ b : SimpleClass (Center C), sphericalS p hs u b * (coeff b i : ℂ) * T b ^ (n+1) =
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (i.repᘁ : C) n) := by
  let := SimpleClass.fintype ℂ C
  apply normalized
  have h := ribbonTrace_twist_pow ℂ R (centralInductionObj ℂ i.rep) (n+1)
  simp only [induction_coeff] at h
  exact h.symm.trans (induction_twist_trace_rotation p hs R (centerBraidingTwist_induced _) _ _)

include unit rules

theorem second (j : Fin 7) :
    ∑ b : SimpleClass (Center C), sphericalS p hs u b * (coeff b (e j) : ℂ) * T b ^ 2 =
      ![1,1,1,0,0,1,1] j := by
  let := SimpleClass.fintype ℂ C
  exact (normalized p hs (e j) 2 _ (second_moment p hs R (centerBraidingTwist_induced _) _)).trans
    (signs p e unit rules j)

theorem third :
    (∑ b : SimpleClass (Center C), sphericalS p hs u b * (coeff b (e 1) : ℂ) * T b ^ 3) ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, moment]
  apply cubic p (selfDual e unit rules 1 rfl)
  change categoryTable ℂ e 1 1 1 = 1
  rw [rules]
  rfl

end CatLib.MoritaClassification.Palcoux
