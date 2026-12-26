/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.GlobalDimSpherical.
-/
module
/-
The global dimension of a fusion category: independence of the duals, and the spherical case.
-/
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.TensorCategory.SimpleClassSum.Properties
public import CatLib.TensorCategory.Semisimple.Spherical.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The global dimension: independence of the duals, and the spherical case -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [AdmitsFusion k C] [PivotalStructure C]
  [TraceSpherical C]

omit [IsAlgClosed k] in
/-- In a spherical fusion category, the scalar `d₊ d₋` of a simple object computed with its
pivotal isomorphism is the square of its dimension. -/
theorem squaredNormOf_pivotalIso (X : C) [Simple X] :
    squaredNormOfIso k (ChosenPivotal.pivotalIso X) = ChosenPivotal.scalarRightDim k X ^ 2 := by
  have hl : quantumTraceToDoubleDual ((ChosenPivotal.pivotalIso X).invᘁ) = ChosenPivotal.rightDim X := by
    simp only [quantumTraceToDoubleDual, ChosenPivotal.rightDim, ChosenPivotal.rightTrace_formula, leftQuantumTrace, inverseQuantumTrace]
    rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have hr : quantumTraceToDoubleDual (ChosenPivotal.pivotalIso X).hom = ChosenPivotal.rightDim X := by
    unfold ChosenPivotal.rightDim
    rw [← ChosenPivotal.trace_eq]
    simp only [quantumTraceToDoubleDual, ChosenPivotal.leftTrace_formula, leftQuantumTrace]
    rw [Category.id_comp]
  rw [squaredNormOfIso_eq_traces]
  unfold ChosenPivotal.scalarRightDim
  rw [← quantumTraceToDoubleDual, ← quantumTraceToDoubleDual, hl, hr, sq]

/-- In a spherical fusion category over an algebraically closed field, the squared norm of a
simple object is the square of its dimension. -/
theorem squaredNorm_eq_scalarDim_sq (X : C) [Simple X] :
    squaredNorm k X = ChosenPivotal.scalarRightDim k X ^ 2 := by
  rw [squaredNorm_eq_squaredNormOf k X (ChosenPivotal.pivotalIso X), squaredNormOf_pivotalIso]

/-- The global dimension of a spherical fusion category over an algebraically closed field is
the sum of the squares of the dimensions of the simple objects, one from each isomorphism
class. -/
theorem globalDim_eq_categoryDim :
    globalDim k C = ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) := by
  rw [globalDim_eq_finsum]
  unfold ChosenPivotal.categoryDim
  exact finsum_congr fun a => squaredNorm_eq_scalarDim_sq k a.rep

end Spherical

end CatLib.TensorCategory
