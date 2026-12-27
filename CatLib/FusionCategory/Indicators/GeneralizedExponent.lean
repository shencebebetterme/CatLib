/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:09:01 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedCyclotomic
public import CatLib.FusionCategory.Indicators.Exponent

/-! # Generalized indicators at the Frobenius–Schur exponent

The period can be chosen independently of the central object, the
ordinary object and both indices. It is the least positive degree
recovering the pivotal dimensions by ordinary rotation.
-/

public section
namespace CatLib
open CategoryTheory FusionCenter IntermediateField
open scoped Classical IntermediateField
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "N" => frobeniusSchurExponent p hs
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "ν" => signedIndicator p r (centerBraidingTwist_induced p)
local notation "ζ" => Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

/-- At the Frobenius–Schur exponent, generalized indicators are cyclotomic
integers. For every coprime integer power the corresponding automorphism
of the cyclotomic field multiplies all admissible windings by that power. -/
theorem generalizedIndicators_at_exponent :
    (∀ (Z : Center C) (V : C) (m l : ℤ), ν Z V m l ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) ∧
      ∀ a : ℤ, IsCoprime a (N : ℤ) →
        ∃ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a ∧
          ∀ (Z : Center C) (V : C) (m l : ℤ), IsCoprime a m →
            ∃ x : ℚ⟮ζ⟯, (x : ℂ) = ν Z V m l ∧ (σ x : ℂ) = ν Z V m (a*l) := by
  have pos : 0 < N := ribbonTwistLevel_pos r
  let : NeZero N := ⟨pos.ne'⟩
  have root : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ pos.ne'
  have period : ∀ i, twistScalar ℂ r i ^ N = 1 := (ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _)
  exact ⟨signedIndicator_mem_cyclotomicRing p hs r (centerBraidingTwist_induced p) period root,
    signedIndicator_cyclotomic_action p hs r (centerBraidingTwist_induced p) period root⟩

end CatLib
