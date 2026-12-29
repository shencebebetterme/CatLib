/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:54:44 +08:00
-/
module

public import CatLib.Models.RankFour.Invariants
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.Classification.RankFour.QuadraticFibonacciTables

/-! # The integral and Fibonacci dimension rows in rank four

Direct multiplication verifies the positive characters. Uniqueness
recovers the actual simple dimensions in any realization, independently
of the ordering in which the representatives were originally chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Model
open CategoryTheory QuadraticConductor
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false

private def integerRow : Model → Fin 4 → ℕ
  | .repD10 => ![1,1,2,2]
  | .repA4 => ![1,3,1,1]
  | _ => fun _ => 1

private theorem integerCharacter {m : Model}
    (row : m = .kleinFour ∨ m = .cyclicFour ∨ m = .repD10 ∨ m = .repA4) :
    m.table.DimensionCharacter (fun i => (integerRow m i : ℝ)) := by
  have check : ∀ v : Model, v = .kleinFour ∨ v = .cyclicFour ∨ v = .repD10 ∨ v = .repA4 →
      (∀ i, 0 < integerRow v i) ∧
      ∀ i j, integerRow v i * integerRow v j = ∑ l, v.table i j l * integerRow v l := by
    decide +kernel
  exact ⟨fun i => by exact_mod_cast (check m row).1 i,
    fun i j => by exact_mod_cast (check m row).2 i j⟩

/-- Perron dimensions of the two generators are the positive golden
ratio. Their product is the dimension of the remaining simple. -/
theorem fibonacci_character :
    fibonacciSquared.table.DimensionCharacter fibonacciDimensions := by
  constructor
  · intro i
    have := Real.goldenRatio_pos
    fin_cases i <;> simp [fibonacciDimensions,fibonacciConstant,fibonacciPhi] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fibonacciDimensions,fibonacciConstant,fibonacciPhi,table,selfDualTable,
        Fin.sum_univ_four,Matrix.cons_val] <;>
        nlinarith only [Real.goldenRatio_sq]

variable {D : Type*} [Category* D] [FusionCategory ℂ D] {m : Model}

/-- Integrality of all objects in a realization of any of the four
integral rows follows by weighting the multiplicities of the simples. -/
theorem integral_of_four_rows (rep : m.Represents D)
    (row : m = .kleinFour ∨ m = .cyclicFour ∨ m = .repD10 ∨ m = .repA4) :
    IsIntegralFusion (C := D) ℂ := by
  obtain ⟨e,he⟩ := rep.numbering
  let := Fintype.ofEquiv (Fin 4) e
  have d (i : Fin 4) : fusionFPDim ℂ (e i).rep = (integerRow m i : ℝ) := by
    rw [← categoryTable_fpDim ℂ e,he,(integerCharacter row).fpDim_eq]
  intro X
  refine ⟨∑ i : Fin 4, (Module.finrank ℂ ((e i).rep ⟶ X) : ℤ) * integerRow m i,?_⟩
  rw [fusionFPDim_sum_simples,← e.sum_comp]
  simp only [d,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

/-- With unit first and the two equal dimensions next, a Fibonacci square
has its standard dimension vector. No compatibility of this numbering
with the multiplication table is assumed. -/
theorem fibonacci_dimensions_of_eq (rep : fibonacciSquared.Represents D)
    (e : Fin 4 ≃ SimpleClass D) (unit : e 0 = fusionUnitClass ℂ)
    (equal : fusionFPDim ℂ (e 1).rep = fusionFPDim ℂ (e 2).rep) :
    fusionFPDim ℂ (e 1).rep = φ ∧ fusionFPDim ℂ (e 3).rep = φ ^ 2 := by
  obtain ⟨f,h⟩ := rep.numbering
  let π := e.trans f.symm
  have fp (i : Fin 4) : fusionFPDim ℂ (e i).rep = fibonacciDimensions (π i) := by
    have t : f (π i) = e i := f.apply_symm_apply _
    rw [← t,← categoryTable_fpDim ℂ f,h,fibonacci_character.fpDim_eq]
  have u : π 0 = 0 := by
    exact f.symm_apply_eq.mpr (unit.trans (fibonacciSquared.table_laws.simple_labels ℂ f h).1.symm)
  rw [fp,fp] at equal ⊢
  have neq : π 1 ≠ π 2 := π.injective.ne (by decide)
  have pair : (π 1 = 1 ∧ π 2 = 2) ∨ (π 1 = 2 ∧ π 2 = 1) := by
    suffices ∀ i j : Fin 4, i ≠ j → fibonacciDimensions i = fibonacciDimensions j →
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) from this _ _ neq equal
    intro i j ne eq
    fin_cases i <;> fin_cases j <;>
      simp [fibonacciDimensions,fibonacciConstant,fibonacciPhi,Matrix.cons_val] at ne eq ⊢ <;>
      linarith only [eq,Real.one_lt_goldenRatio,Real.sqrt_nonneg 5]
  have three : π 3 = 3 := by
    obtain ⟨i,hi⟩ := π.surjective 3
    fin_cases i <;> simp only [Fin.reduceFinMk] at hi
    · exact ((by decide : (0:Fin 4) ≠ 3) (u.symm.trans hi)).elim
    · rcases pair with ⟨a,_⟩|⟨a,_⟩ <;> simp [a] at hi
    · rcases pair with ⟨_,a⟩|⟨_,a⟩ <;> simp [a] at hi
    · exact hi
  rcases pair with ⟨a,_⟩|⟨a,_⟩ <;>
    simp [three,a,fibonacciDimensions,fibonacciConstant,fibonacciPhi,Real.goldenRatio_sq,add_comm]

end CatLib.RankFour.Model
