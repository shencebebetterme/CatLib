/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:38:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Left and right dimensions in a pivotal fusion category

The two traces of the identity are exchanged by taking duals and, over
`ℂ`, by complex conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- Choose the trace used to evaluate the identity of an object. -/
inductive PivotalSide
  | left
  | right

namespace PivotalSide

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (p : PivotalStructure C)

/-- With CatLib's right duals, the two traces of the identity give
`p.dim X` and `p.dim (Xᘁ : C)`, respectively. -/
def dim (a : PivotalSide) (X : C) : k :=
  match a with
  | .left => pivotalDimension k p X
  | .right => pivotalDimension k p (Xᘁ : C)

/-- The dimension on either side is additive over a simple decomposition. -/
theorem dim_sum_simples [Fintype (SimpleClass C)] (a : PivotalSide) (X : C) :
    a.dim k p X = ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : k) * a.dim k p i.rep := by
  cases a
  · exact pivotalDimension_sum_simples k p X
  · exact pivotalDimension_dual_sum k p X

/-- Both traces assign dimension one to a representative of the tensor unit. -/
theorem dim_unit (a : PivotalSide) : a.dim k p (fusionUnitClass k).rep = 1 := by
  let e := fusionUnitClassRepIso (C := C) k
  cases a
  · exact (congrArg _ (pivotalDimension_iso p e)).trans (pivotalDimension_unit_over k p)
  · let := RightRigidCategory.rightDual (𝟙_ C)
    exact (congrArg _ (pivotalDimension_iso p ((dualIso e).symm ≪≫ unitRightDual))).trans
      (pivotalDimension_unit_over k p)

/-- Interchange the two pivotal traces. -/
def swap : PivotalSide → PivotalSide
  | .left => .right
  | .right => .left

@[simp] theorem swap_swap (a : PivotalSide) : a.swap.swap = a := by cases a <;> rfl

/-- Passing to the dual label interchanges the two pivotal dimensions. -/
theorem dim_dualClass (a : PivotalSide) (i : SimpleClass C) :
    a.dim k p (fusionDualClass k i).rep = a.swap.dim k p i.rep := by
  let := simple_rightDual k i.rep
  let e := SimpleClass.repOfIso (i.repᘁ : C)
  cases a
  · exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (pivotalDimension_iso p e)
  · exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p (p.iso.app i.rep ≪≫ dualIso e).symm)

end PivotalSide

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)

/-- For every object of a complex pivotal fusion category, the two dimensions
are complex conjugates. -/
theorem PivotalSide.conj_dim (a : PivotalSide) (X : C) :
    conj (a.dim ℂ p X) = a.swap.dim ℂ p X := by
  rw [a.dim_sum_simples ℂ p, a.swap.dim_sum_simples ℂ p, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_natCast]
  apply congrArg (_ * ·)
  let := simple_rightDual ℂ i.rep
  have h : pivotalDimension ℂ p (i.repᘁ : C) = conj (pivotalDimension ℂ p i.rep) :=
    (congrArg _ (pivotalDimension_iso p (SimpleClass.repOfIso (i.repᘁ : C)).symm)).trans
      (pivotalDimension_dual_conj p i)
  cases a
  · exact h.symm
  · exact (congrArg conj h).trans (Complex.conj_conj _)

end CatLib
