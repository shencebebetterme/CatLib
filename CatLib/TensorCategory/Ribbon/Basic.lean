/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import CatLib.TensorCategory.Modular
public import CatLib.TensorCategory.Ribbon.Structure

public import CatLib.TensorCategory.Module.ModuleBraided
public import CatLib.TensorCategory.Pivotal.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Ribbon traces and the modularity test (EGNO §§8.9–8.15) -/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- For a finite-dimensional Hopf algebra `H/k` the book asks whether iterating
its antipode `2 * dim H` times always gives the identity (Remark 8.9.10). -/
def AntipodeTwiceDimensionQuestion (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Prop :=
  (HopfAlgebra.antipode k : H → H)^[2 * Module.finrank k H] = id

/-- In a rigid symmetric category `C` the identity twist obeys balancing because the two
successive crossings cancel. Its dual is again the identity. -/
def symmetricRibbon (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [RigidCategory C] : RibbonStructure C where
  θ := Iso.refl _
  tensor X Y := by simp [doubleBraiding]
  ribbon X := by simp

section Matrix

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [RightRigidCategory C]

/-- The S-matrix of the chosen ribbon structure, with no normalization. -/
abbrev RibbonStructure.sMatrix (r : RibbonStructure C) :=
  TensorCategory.sMatrix k r.θ

/-- A ribbon structure is modular when the pairing on simple classes is nondegenerate. -/
abbrev RibbonStructure.IsModular (r : RibbonStructure C) : Prop :=
  TensorCategory.IsModular k r.θ

end Matrix

variable [RigidCategory C]

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- Evaluate a Hopf link by identifying the endomorphisms of the unit with the base field. -/
theorem RibbonStructure.sMatrix_apply (r : RibbonStructure C) (i j : SimpleClass C) :
    r.sMatrix k i j = (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
      (r.trace (doubleBraiding i.rep j.rep).hom) :=
  TensorCategory.endScalar_eq_unitEndEquiv k _

/-- A ribbon fusion category is premodular for its twist. -/
theorem RibbonStructure.premodular (r : RibbonStructure C) :
    TensorCategory.IsPremodular k r.θ :=
  ⟨AdmitsFusion.ofExisting k C, r.isRibbonTwist⟩

/-- Test modularity by the determinant in an arbitrary enumeration of the simple classes. -/
theorem RibbonStructure.isModular_iff_det_ne_zero (r : RibbonStructure C)
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    r.IsModular k ↔ (r.sMatrix k).det ≠ 0 := by
  rw [RibbonStructure.IsModular, TensorCategory.isModular_iff_isUnit_sMatrix,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, and_iff_right (r.premodular k)]

/-- Compute the modularity determinant on any finite set of simple labels. -/
theorem RibbonStructure.isModular_iff_det_submatrix_ne_zero (r : RibbonStructure C)
    {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ SimpleClass C) :
    r.IsModular k ↔ ((r.sMatrix k).submatrix e e).det ≠ 0 := by
  classical
  let := Fintype.ofEquiv I e
  rw [r.isModular_iff_det_ne_zero k, Matrix.det_submatrix_equiv_self]

/-- A nonsingular matrix computed from Hopf links with a common normalization
certifies modularity. The normalization need not be cancelled entry by entry. -/
theorem RibbonStructure.isModular_of_scaled_sMatrix (r : RibbonStructure C)
    {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ SimpleClass C)
    {a : k} {M : Matrix I I k} (h : a • (r.sMatrix k).submatrix e e = M)
    (hu : IsUnit M) : r.IsModular k := by
  apply (r.isModular_iff_det_submatrix_ne_zero k e).mpr
  have nz := ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
  rw [← h, Matrix.det_smul] at nz
  exact right_ne_zero_of_mul nz

/-- For the simple labels `I` and their dimensions `d`, this is the Gauss sum
with weight `twist`. Use the inverse twists for the negative Gauss sum. -/
def modularGaussSum {I : Type*} [Fintype I] (twist : I → kˣ) (d : I → k) : k :=
  ∑ i, (twist i : k) * d i ^ 2

/-- In the pointed case every simple has dimension one. The positive Gauss sum
for the pre-metric form `Q` is the ordinary sum of its values (Example 8.15.2). -/
theorem PreMetricForm.pointedGaussSum {G : Type*} [CommGroup G] [Fintype G]
    (Q : PreMetricForm k G) :
    modularGaussSum k Q.q (fun _ ↦ 1) = ∑ g, (Q.q g : k) := by
  simp [modularGaussSum]

end CatLib
