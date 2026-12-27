/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/TensorCat/ModularLift.lean.
-/
module

public import CatLib.NumberTheory.IndicatorCyclotomicField
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # Torsion bound in the field of indicator values -/

public section
namespace CatLib

/-- With a primitive root present the indicator field is the entire
cyclotomic extension. -/
theorem indicatorValueField_isCyclotomicExtension {k : Type*} [Field k] [CharZero k]
    {N : ℕ} [NeZero N] {ζ : k} (hζ : IsPrimitiveRoot ζ N) :
    IsCyclotomicExtension {N} ℚ (indicatorValueField k N) := by
  rw [indicatorValueField_eq_adjoin_root hζ]
  have hζalg : IsAlgebraic ℚ ζ :=
    ((hζ.isIntegral (NeZero.pos N)).tower_top (A := ℚ)).isAlgebraic
  change IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg]
  exact hζ.adjoin_isCyclotomicExtension ℚ

/-- The torsion order in the field of n-th roots of unity divides twice n. -/
theorem indicatorValueField_pow_two_mul {k : Type*} [Field k] [CharZero k] {N : ℕ} [NeZero N]
    {ζ : k} (hζ : IsPrimitiveRoot ζ N) {ω : k}
    (hω : ω ∈ indicatorValueField k N) (hfin : IsOfFinOrder ω) :
    ω ^ (2 * N) = 1 := by
  have := indicatorValueField_isCyclotomicExtension hζ
  have : NumberField (indicatorValueField k N) := IsCyclotomicExtension.numberField {N} ℚ _
  let w : indicatorValueField k N := ⟨ω, hω⟩
  have hwfin : IsOfFinOrder w := by
    obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext hm1⟩
  have hdvd := (IsPrimitiveRoot.orderOf w).dvd_of_isCyclotomicExtension N hwfin.orderOf_pos.ne'
  have h1 : w ^ (2 * N) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact congrArg Subtype.val h1

end CatLib
