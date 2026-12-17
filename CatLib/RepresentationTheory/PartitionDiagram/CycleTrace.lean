/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:53:39 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Spread
public import CatLib.RepresentationTheory.PartitionDiagram.Survivors
public import Mathlib.LinearAlgebra.Trace

/-! # A trace identity for short rows

On a row of length r, impose distinctness of the r colors and rotate by
one cycle. For any shorter row as source, the resulting trace, even with
an endomorphism acting on that source, is the trace with empty target.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

/-- The two commuting actions of endomorphisms on a hom space. -/
def act (k : Type) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} (p : X ⟶ X) (q : Y ⟶ Y) : Module.End k (X ⟶ Y) :=
  Linear.leftComp k Y p ∘ₗ Linear.rightComp k X q

@[simp] theorem act_apply {X Y : C} (p : X ⟶ X) (q : Y ⟶ Y) (f : X ⟶ Y) :
    act k p q f = p ≫ f ≫ q := rfl

variable {t : k} {X Y : Row t}

/-- The color test followed by a permutation. -/
def testCycle (σ : Equiv.Perm Y) : Y ⟶ Y := relabel σ ≫ distinct Y

theorem cycle_diagonal_zero (σ : Equiv.Perm Y) (cycle : Transitive σ)
    (short : Fintype.card X < Fintype.card Y) (P : Setoid (X ⊕ Y))
    (hP : P ∉ Set.range (spread Y)) (p : X ⟶ X) :
    coeff P (p ≫ diagram P ≫ testCycle σ) = 0 := by
  by_cases h : output P = ⊥
  · rw [testCycle, ← Category.assoc _ (relabel _), ← Category.assoc p _ (distinct Y),
        coeff_distinct _ h, ← Category.assoc]
    induction p using hom_induction with
    | zero => simp
    | add a b ha hb => simp only [Preadditive.add_comp, map_add, ha, hb, add_zero]
    | smul r a ha => simp only [Linear.smul_comp, map_smul, ha, smul_zero]
    | basis Q =>
      have ne : compose (compose Q P) (graph σ) ≠ P :=
        fun e => hP (mem_range_spread P (fixed_isolated Q P σ cycle short h e))
      rw [diagram_comp, Linear.smul_comp, relabel, diagram_comp, map_smul, map_smul,
        coeff_diagram, ite_eq_right ne, smul_zero, smul_zero]
  · rw [testCycle, ← Category.assoc _ (relabel _), relabel, diagram_comp,
      Linear.smul_comp, comp_distinct_zero _ (fun e => h (output_rotate P σ e)),
      smul_zero, Limits.comp_zero, map_zero]

theorem cycle_diagonal (σ : Equiv.Perm Y) (p : X ⟶ X) (P : Setoid (X ⊕ Empty)) :
    coeff (spread Y P) (p ≫ diagram (spread Y P) ≫ testCycle σ) =
      coeff P (p ≫ diagram P ≫ 𝟙 (empty t)) := by
  rw [diagram_spread, testCycle, Category.assoc, ← Category.assoc (independent _),
    independent_relabel, ← Category.assoc _ _ (distinct Y), ← Category.assoc p _ (distinct Y),
    coeff_distinct _ (spread_output _ _), ← Category.assoc, coeff_independent, Category.comp_id]

theorem trace_diagrams (L : Module.End k (X ⟶ Y)) [Fintype (Setoid (X ⊕ Y))] :
    LinearMap.trace k _ L = ∑ P, coeff P (L (diagram P)) := by
  let b : Module.Basis (Setoid (X ⊕ Y)) k (X ⟶ Y) := Finsupp.basisSingleOne
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro P _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem trace_short_row (σ : Equiv.Perm Y) (cycle : Transitive σ)
    (short : Fintype.card X < Fintype.card Y) (p : X ⟶ X) :
    LinearMap.trace k _ (act k p (testCycle σ)) =
      LinearMap.trace k _ (act k p (𝟙 (empty t))) := by
  let := Fintype.ofFinite (Setoid (X ⊕ Y))
  let := Fintype.ofFinite (Setoid (X ⊕ Empty))
  let : Fintype (Setoid (X ⊕ empty t)) := inferInstanceAs (Fintype (Setoid (X ⊕ Empty)))
  rw [trace_diagrams, trace_diagrams]
  exact (Fintype.sum_of_injective (spread Y) (spread_injective Y) _ _
    (fun P h => cycle_diagonal_zero σ cycle short P h p)
    (fun P => (cycle_diagonal σ p P).symm)).symm

end CatLib.PartitionDiagram
