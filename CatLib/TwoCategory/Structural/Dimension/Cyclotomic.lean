/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:25:55 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Basic
public import CatLib.FusionCategory.Dimension.IntrinsicCyclotomic

/-! # Arithmetic of the Douglas–Reutter dimension

A loop category contributes a totally positive cyclotomic integer. The
global sum uses its reciprocal, so only membership in the real cyclotomic
field is asserted for the global value.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

theorem loopDim_arithmetic (X : B) [SimpleObject X] :
    loopDim k X ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (loopDim k X) ∧
      IsTotallyPositiveAlgebraic (loopDim k X) := by
  let := endFusion k X
  exact FusionCategory.intrinsicDim_arithmetic k (X ⟶ X)

theorem componentDim_arithmetic (c : Components k B) :
    componentDim k c ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (componentDim k c) ∧
      IsTotallyPositiveAlgebraic (componentDim k c) := by
  induction c using Quotient.inductionOn with
  | _ X =>
    let := X.property
    rw [show componentDim k ⟦X⟧ = loopDim k X.1 from componentDim_componentOf k X.1]
    exact loopDim_arithmetic k X.val

variable (B) [Finite (Components k B)]

theorem dimension_mem_maxCyclotomicReal : dimension k B ∈ maxCyclotomicReal k := by
  let := Fintype.ofFinite (Components k B)
  rw [dimension_eq_sum]
  exact Subfield.sum_mem _ fun c _ => inv_mem (componentDim_arithmetic k c).1

/-- All loop dimensions, all component contributions and their sum belong
to a single finite cyclotomic field. Only the components must be finite. -/
theorem dimension_cyclotomic :
    ∃ n : ℕ, n ≠ 0 ∧ dimension k B ∈ indicatorValueField k n ∧
      (∀ c : Components k B, componentDim k c ∈ indicatorValueField k n) ∧
      ∀ X : B, [SimpleObject X] → loopDim k X ∈ indicatorValueField k n := by
  obtain ⟨n, hn, h⟩ := exists_common_indicatorValueField
    (f := componentDim k (B := B)) fun c => maxCyclotomicReal_le (componentDim_arithmetic k c).1
  refine ⟨n, hn, ?_, h, fun X _ => by simpa using h (componentOf k X)⟩
  let := Fintype.ofFinite (Components k B)
  rw [dimension_eq_sum]
  exact sum_mem fun c _ => inv_mem (h c)

end CatLib.TwoCategory
