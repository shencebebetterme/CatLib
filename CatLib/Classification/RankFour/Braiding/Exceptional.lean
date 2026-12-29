/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:02:34 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.Center

/-!
# No braiding for the Haagerup H₁ and adjoint E₈ rings

In both tables any nontrivial tensor-closed subcategory contains
the first nonunit label. Its dimension has a quadratic equation
excluding integer roots. Thus the Müger center would be trivial.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory QuarticPrimitive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (e : Fin 4 ≃ SimpleClass C)

private lemma first_integral [BraidedCategory C]
    (m : Model) (h : categoryTable ℂ e = m.table)
    (outside : ∀ i, LowRankModular.four i ≠ m)
    (gen : ∀ i, i ≠ 0 → ∃ j, m.table i i j ≠ 0 ∧ (j = 1 ∨ m.table j j 1 ≠ 0)) :
    ∃ n : ℤ, dim e 1 = n := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨i,hi,zi⟩ := m.nonunit_transparent e h outside
  obtain ⟨j,hj,step⟩ := gen i hi
  have zj := m.transparent_summand e h i i j zi zi hj
  apply transparent_integral (e 1)
  rcases step with rfl|step
  · exact zj
  exact m.transparent_summand e h j j 1 zj zj step

/-- The even part H₁ of the Haagerup subfactor cannot be braided. -/
theorem haagerupH1_no_braiding (h : categoryTable ℂ e = haagerupH1.table) :
    IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  let := Fintype.ofEquiv _ e
  obtain ⟨n,eq⟩ := first_integral e .haagerupH1 h (by decide) (by decide)
  have u := dim_unit e (haagerupH1.table_laws.simple_labels ℂ e h).1
  have pos := (dim_character e).positive
  have xx := (dim_character e).map_mul 1 1
  have xy := (dim_character e).map_mul 1 2
  have xz := (dim_character e).map_mul 1 3
  simp [h,table,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,u] at xx xy xz
  have ne : dim e 1 - 1 ≠ 0 := by
    intro bad
    rw [sub_eq_zero.mp bad] at xx
    linarith only [xx,pos 3]
  have y : dim e 2 = dim e 1 + 1 := by
    apply mul_left_cancel₀ ne
    linear_combination xy - xx
  have q : dim e 1 ^ 2 = dim e 1 + 3 := by
    apply mul_left_cancel₀ (pos 1).ne'
    linear_combination xz + y + (dim e 1 - 1)*xx
  rw [eq] at q
  have z : n^2 = n + 3 := by exact_mod_cast q
  have p : 0 < n := by exact_mod_cast (pos 1).trans_eq eq
  rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with hn | hn <;> nlinarith

/-- The adjoint E₈ table cannot be braided. -/
theorem adjointE8_no_braiding (h : categoryTable ℂ e = adjointE8.table) :
    IsEmpty (BraidedCategory C) := by
  constructor
  intro b
  let := Fintype.ofEquiv _ e
  obtain ⟨n,eq⟩ := first_integral e .adjointE8 h (by decide) (by decide)
  have u := dim_unit e (adjointE8.table_laws.simple_labels ℂ e h).1
  have xx := (dim_character e).map_mul 1 1
  simp [h,table,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,u,eq] at xx
  have z : n*n = 1 + n := by exact_mod_cast xx
  have p : 0 < n := by exact_mod_cast ((dim_character e).positive 1).trans_eq eq
  rcases (show n ≤ 1 ∨ 2 ≤ n by omega) with hn | hn <;> nlinarith

end CatLib.RankFour.Model
