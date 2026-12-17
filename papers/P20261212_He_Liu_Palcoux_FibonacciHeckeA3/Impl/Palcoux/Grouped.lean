/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Indicators
public import CatLib.FusionCategory.Indicators.GroupedSpectrum

/-! # Grouped twist moments on the exceptional ring -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux

open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ R

/-- Expand the rotation trace on an arbitrary object in the simple basis. -/
theorem moment_object {ι : Type*} [Fintype ι] (e : ι ≃ SimpleClass C) (X : C) (n : ℕ) :
    LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Xᘁ : C) n) =
      ∑ j : ι, (Module.finrank ℂ ((e j).rep ⟶ X) : ℂ) *
        ∑ b : SimpleClass (Center C), sphericalS p hs u b * (coeff b (e j) : ℂ) * T b ^ (n+1) := by
  let := SimpleClass.fintype ℂ C
  have mult (b : SimpleClass (Center C)) :
      Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ X) =
        ∑ j : ι, Module.finrank ℂ ((e j).rep ⟶ X) * coeff b (e j) := by
    refine (adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 b.rep X).finrank_eq.trans ?_
    refine (hom_finrank_image ℂ (𝟭 C) b.rep.1 X).trans ?_
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (simple_hom_finrank_swap ℂ (e j).rep b.rep.1).symm
  have nz := sphericalGlobalDimension_ne_zero p hs
  apply mul_left_cancel₀ nz
  rw [← induction_twist_trace_rotation p hs R (centerBraidingTwist_induced _) X n,
      ribbonTrace_twist_pow]
  conv_lhs => simp only [mult,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold sphericalS centerNormalizedS
  rw [Matrix.of_apply, ModularDimension.sMatrix_vacuum]
  field_simp

/-- All divisors of the degree use the same list of integral eigenvalues. -/
theorem grouped {ι : Type*} [Fintype ι] (e : ι ≃ SimpleClass C)
    (m a : ℕ) (hm : 0 < m) (ha : 0 < a) (X : C) :
    ∃ z : Fin (Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject X (m*a))) → ℂ,
      (∀ j, IsIntegral ℤ (z j)) ∧ ∀ b c : ℕ, b*c = a → ∑ j, z j ^ b =
        ∑ l : ι, (Module.finrank ℂ ((e l).rep ⟶ tensorPowerObject X b) : ℂ) *
          ∑ i : SimpleClass (Center C), sphericalS p hs u i * (coeff i (e l) : ℂ) * T i ^ (m*c) := by
  have pos := Nat.mul_pos hm ha
  obtain ⟨z,root,tr⟩ := grouped_rotation_spectrum p X (m*a) pos
  refine ⟨z, fun j => IsIntegral.of_pow pos (by rw [root]; exact isIntegral_one), ?_⟩
  intro b c bc
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at bc; omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hc).ne'
  have eq : b*d.succ = m*a := by rw [← hd, mul_left_comm,bc]
  rw [hd]
  exact (tr b d eq).trans (moment_object p hs e _ d)

end CatLib.MoritaClassification.Palcoux
