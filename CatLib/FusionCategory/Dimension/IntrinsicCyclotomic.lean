/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:25:05 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Intrinsic
public import CatLib.NumberTheory.MaxCyclotomic
import CatLib.QuantumTopology.GlobalDimension
import CatLib.TensorCategory.GlobalDim.TotallyPositive.Theorems

/-! # Real cyclotomicity of the intrinsic dimension

The spherical cover and its Drinfeld center (R222) work over the original
algebraically closed field. The total positivity statement uses CatLib's
embeddings of the algebraic part of that field.
-/

@[expose] public section
namespace CatLib.FusionCategory
open CategoryTheory FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C]

/-- The intrinsic dimension is a totally positive real cyclotomic integer.
Neither a pivotal structure nor an embedding of the base field is required. -/
theorem intrinsicDim_arithmetic :
    intrinsicDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (intrinsicDim k C) ∧
      IsTotallyPositiveAlgebraic (intrinsicDim k C) := by
  let := AdmitsFusion.ofExisting k C
  obtain ⟨h, i, _⟩ := CatLib.TensorCategory.globalDim_mem_maxCyclotomicReal_proved k C
  rw [QuantumTopology.globalDim] at h i
  exact ⟨h, i, intrinsicDim_totallyPositive k C⟩

theorem intrinsicDim_mem_maxCyclotomicReal :
    intrinsicDim k C ∈ maxCyclotomicReal k := (intrinsicDim_arithmetic k C).1

theorem intrinsicDim_isIntegral : IsIntegral ℤ (intrinsicDim k C) :=
  (intrinsicDim_arithmetic k C).2.1

theorem intrinsicDim_cyclotomic :
    ∃ n : ℕ, n ≠ 0 ∧ intrinsicDim k C ∈ indicatorValueField k n :=
  mem_maxCyclotomic_iff.mp (maxCyclotomicReal_le (intrinsicDim_mem_maxCyclotomicReal k C))

/-- The same statement for the sum of the products of the two traces,
with arbitrary double-dual comparisons on the simple representatives. -/
theorem categoricalDimOfIso_arithmetic
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (categoricalDimOfIso k s) ∧
      IsTotallyPositiveAlgebraic (categoricalDimOfIso k s) := by
  rw [← intrinsicDim_eq k C s]
  exact intrinsicDim_arithmetic k C

end CatLib.FusionCategory
