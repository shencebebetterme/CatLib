/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:37:30 +08:00
-/
module

public import CatLib.Modular.Realization
public import CatLib.Modular.DatumArithmetic
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.FusionCategory.Indicators.WindingArithmetic
import CatLib.Modular.CategoricalDimensionQuotient
import CatLib.FusionCategory.Finiteness.ModuleTables

/-! # Indicator obstructions for joint modular data

The Bantay sum uses only the integral row products, the vacuum row and
the diagonal of an abstract modular datum. In every categorification it
agrees with the categorical rotation trace. This imposes cyclotomic
integrality in every positive degree and a sharper sign test in degree two.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Frobenius–Schur indicator candidate calculated solely from S and T. -/
def indicator (D : ModularDatum ℂ I) (n : ℕ) (a : I) : ℂ :=
  ModularData.bantaySum (fun i j k => (D.based.coeff i j k).toNat)
    (D.S D.vacuum) (fun i => (↑(D.T i)⁻¹ : ℂ)) n a /
      ∑ i, D.S D.vacuum i ^ 2

variable {D : ModularDatum ℂ I}

namespace Categorification
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (Q : D.Categorification C)

theorem dimension_eq (i : I) :
    ribbonSimpleDimensionOver ℂ Q.ribbon (Q.indices i) = D.S D.vacuum i := by
  let := Fintype.ofEquiv I Q.indices
  rw [← Q.sMatrix_eq, ModularDimension.vacuum_label Q, sMatrix_vacuum_over]

theorem indicator_eq [Fintype (SimpleClass C)] (n : ℕ) (a : I) :
    D.indicator n a = ribbonIndicatorNumerator ℂ Q.ribbon n (Q.indices a) /
      ∑ j, ribbonSimpleDimensionOver ℂ Q.ribbon j ^ 2 := by
  unfold indicator ribbonIndicatorNumerator ModularData.bantaySum
  congr 1
  · rw [← Equiv.sum_comp Q.indices]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Q.indices]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [ModularDimension.coeff_eq_multiplicity Q, Int.toNat_natCast, Q.twistScalar_eq,
      Q.twistScalar_eq, Q.dimension_eq, Q.dimension_eq]
  · rw [← Equiv.sum_comp Q.indices]
    exact Finset.sum_congr rfl fun i _ => by rw [Q.dimension_eq]

/-- The degree-two formula recovers the trace of pivotal transposition. -/
theorem indicator_two (a : I) : D.indicator 2 a =
    secondIndicator Q.ribbon.toBraidingTwist.toPivotal (Q.indices a).rep := by
  let := Fintype.ofEquiv I Q.indices
  rw [Q.indicator_eq, ← modular_secondIndicator Q.ribbon Q.modular]
  exact mul_div_cancel_left₀ _ (ribbonGlobalDimension_ne_zero_over ℂ Q.ribbon Q.modular)

/-- Positive-degree indicators are traces of finite-order rotations. -/
theorem indicator_succ (a : I) (n : ℕ) :
    D.indicator (n+1) a = LinearMap.trace ℂ _
      (cyclicRotationLinear ℂ Q.ribbon.toBraidingTwist.toPivotal ((Q.indices a).repᘁ : C) n) := by
  let := Fintype.ofEquiv I Q.indices
  rw [Q.indicator_eq, ← modular_rotationIndicator Q.ribbon Q.modular]
  exact mul_div_cancel_left₀ _ (ribbonGlobalDimension_ne_zero_over ℂ Q.ribbon Q.modular)

include Q in
/-- A self-dual label has indicator ±1. Every other label has indicator zero. -/
theorem indicator_two_sq (a : I) :
    D.indicator 2 a ^ 2 = if D.based.dual a = a then 1 else 0 := by
  rw [Q.indicator_two]
  have dual : Q.indices (D.based.dual a) = fusionDualClass ℂ (Q.indices a) :=
    Q.toCategorification.indices_dual ℂ a
  split_ifs with h
  · rw [h] at dual
    let e : (Q.indices a).rep ≅ ((Q.indices a).repᘁ : C) :=
      eqToIso (congrArg SimpleClass.rep dual) ≪≫ fusionDualClassRepIso ℂ (Q.indices a)
    rcases secondIndicator_selfDual Q.ribbon.toBraidingTwist.toPivotal _ e with eq | eq <;>
      simp [eq]
  · rw [secondIndicator_of_not_selfDual, zero_pow (by decide : 2 ≠ 0)]
    rintro ⟨e⟩
    apply h
    apply Q.indices.injective
    rw [dual]
    exact SimpleClass.eq_of_iso (fusionDualClassRepIso ℂ (Q.indices a) ≪≫ e.symm)

end Categorification

namespace IsRealizable
variable (h : D.IsRealizable)
include h

/-- An arithmetic obstruction in every positive degree. -/
theorem indicator_cyclotomic (a : I) (n : ℕ) :
    IsIntegral ℤ (D.indicator (n+1) a) ∧
      D.indicator (n+1) a ∈ indicatorValueField ℂ (n+1) := by
  obtain ⟨C, _, _, ⟨Q⟩⟩ := h
  rw [Q.indicator_succ]
  simpa only [pow_one] using cyclicRotationTrace_pow_integral
    Q.ribbon.toBraidingTwist.toPivotal ((Q.indices a).repᘁ : C) n 1

theorem indicator_two_sq (a : I) :
    D.indicator 2 a ^ 2 = if D.based.dual a = a then 1 else 0 := by
  obtain ⟨C, _, _, ⟨Q⟩⟩ := h
  exact Q.indicator_two_sq a

end IsRealizable
end CatLib.ModularDatum
