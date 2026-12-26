/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.GlobalDimSpherical.
-/
module
/-
The global dimension of a fusion category: independence of the duals, and the spherical case.
-/
public import Canon.Lemmas.TensorCat.GlobalDimSpherical
public import Canon.Lemmas.TensorCat.SimpleClassSum.Additional
public import Canon.TensorCat.SemisimpleSpherical.Additional

@[expose] public section
/-! # The global dimension: independence of the duals, and the spherical case -/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
  [IsSpherical C]

omit [IsAlgClosed k] in
/-- In a spherical fusion category, the scalar `d₊ d₋` of a simple object computed with its
pivotal isomorphism is the square of its dimension. -/
theorem squaredNormOf_pivotalIso (X : C) [Simple X] :
    squaredNormOf k (PivotalCategoryB.pivotalIso X) = PivotalCategoryB.scalarDim k X ^ 2 := by
  have hl : quantumTraceB ((PivotalCategoryB.pivotalIso X).invᘁ) = PivotalCategoryB.dim X := by
    unfold quantumTraceB PivotalCategoryB.dim PivotalCategoryB.leftTrace
    rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have hr : quantumTraceB (PivotalCategoryB.pivotalIso X).hom = PivotalCategoryB.dim X := by
    unfold PivotalCategoryB.dim
    rw [IsSpherical.leftTrace_eq_rightTrace]
    unfold quantumTraceB PivotalCategoryB.rightTrace
    rw [Category.id_comp]
  rw [squaredNormOf_eq]
  unfold PivotalCategoryB.scalarDim
  rw [hl, hr, sq]

/-- In a spherical fusion category over an algebraically closed field, the squared norm of a
simple object is the square of its dimension. -/
theorem squaredNorm_eq_scalarDim_sq (X : C) [Simple X] :
    squaredNorm k X = PivotalCategoryB.scalarDim k X ^ 2 := by
  rw [squaredNorm_eq_squaredNormOf k X (PivotalCategoryB.pivotalIso X), squaredNormOf_pivotalIso]

/-- The global dimension of a spherical fusion category over an algebraically closed field is
the sum of the squares of the dimensions of the simple objects, one from each isomorphism
class. -/
theorem globalDim_eq_categoryDim :
    globalDim k C = PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  rw [globalDim_eq_finsum]
  unfold PivotalCategoryB.categoryDim
  exact finsum_congr fun a => squaredNorm_eq_scalarDim_sq k a.out

end Spherical

end TensorCat
