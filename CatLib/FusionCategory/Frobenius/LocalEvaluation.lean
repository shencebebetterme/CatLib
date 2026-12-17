/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:06:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantLocalization
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Evaluation of local invariants at a closed point

Evaluation at a maximal ideal extends to its local ring. A fraction
specializes to zero exactly when its numerator belongs to the point,
so nonzero residues detect units.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]

local notation "R" => InvariantAlgebra X
local notation "Rₘ" => Localization.AtPrime m

theorem evaluation_denominator_unit (s : m.primeCompl) : IsUnit (evaluation X m s) :=
  isUnit_iff_ne_zero.mpr (fun h ↦ s.property ((evaluation_eq_zero X m s).mp h))

/-- The residue character of the local ring of the invariant algebra. -/
def localEvaluation : Rₘ →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (f := evaluation X m) (evaluation_denominator_unit X m)

@[simp] theorem localEvaluation_algebraMap (r : R) :
    localEvaluation X m (algebraMap R Rₘ r) = evaluation X m r :=
  IsLocalization.lift_eq (g := (evaluation X m).toRingHom) (S := Rₘ)
    (evaluation_denominator_unit X m) r

/-- The value on a fraction is the ratio of the two specializations. -/
theorem localEvaluation_mk' (r : R) (s : m.primeCompl) :
    localEvaluation X m (IsLocalization.mk' Rₘ r s) =
      evaluation X m r / evaluation X m s := by
  apply (eq_div_iff (evaluation_denominator_unit X m s).ne_zero).mpr
  rw [← localEvaluation_algebraMap, ← localEvaluation_algebraMap, ← map_mul,
    IsLocalization.mk'_spec]

theorem localEvaluation_detects (a : Rₘ) : localEvaluation X m a ≠ 0 → IsUnit a := by
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl a
  rw [IsLocalization.AtPrime.isUnit_mk'_iff Rₘ m, Ideal.mem_primeCompl_iff,
    localEvaluation_mk']
  intro h hr
  exact h (by rw [(evaluation_eq_zero X m r).mpr hr, zero_div])

@[simp] theorem localEvaluation_eq_zero (a : Rₘ) :
    localEvaluation X m a = 0 ↔ a ∈ IsLocalRing.maximalIdeal Rₘ := by
  change localEvaluation X m a = 0 ↔ ¬ IsUnit a
  exact ⟨fun h hu ↦ (hu.map (localEvaluation X m)).ne_zero h,
    fun hn ↦ by_contra fun ne ↦ hn (localEvaluation_detects X m a ne)⟩

end CatLib.Frobenius.BraidCoinvariants
