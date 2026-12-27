/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:52:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Finite
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Free
public import CatLib.TensorCategory.Center.RelativeDimensionAbelian

/-! # Finiteness of a relative center with a nonrigid target

A finite monoidal category need not be rigid. It suffices that the
objects against which one crosses have duals. This occurs for the
translation action of a finite multitensor category on a module dual.

See Kong–Zheng, *The center functor is fully faithful*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor provides left duals for its values. -/
@[instance_reducible] def imageLeftDual [LeftRigidCategory C] (X : C) : HasLeftDual (F.obj X) :=
  { leftDual := F.obj (ᘁX), exact := mapExactPairing F (ᘁX) X }

/-- A monoidal functor provides right duals for its values. -/
@[instance_reducible] def imageRightDual [RightRigidCategory C] (X : C) : HasRightDual (F.obj X) :=
  { rightDual := F.obj (Xᘁ), exact := mapExactPairing F X (Xᘁ) }

section Tensor
variable [HasFiniteColimits D] [∀ X : C, HasLeftDual (F.obj X)]
  [∀ X : C, HasRightDual (F.obj X)]

/-- Left tensoring in a relative center is right exact if it is so after forgetting. -/
theorem tensorLeft_rightExact (X : RelativeCenter F)
    [PreservesFiniteColimits (tensorLeft X.1)] : PreservesFiniteColimits (tensorLeft X) := by
  let : PreservesFiniteColimits (tensorLeft X ⋙ forget F) :=
    comp_preservesFiniteColimits (forget F) (tensorLeft X.1)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget F)

/-- Right tensoring satisfies the same right exactness criterion. -/
theorem tensorRight_rightExact (X : RelativeCenter F)
    [PreservesFiniteColimits (tensorRight X.1)] : PreservesFiniteColimits (tensorRight X) := by
  let : PreservesFiniteColimits (tensorRight X ⋙ forget F) :=
    comp_preservesFiniteColimits (forget F) (tensorRight X.1)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget F)

end Tensor

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [RigidCategory C] [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [MonoidalPreadditive D] [MonoidalLinear k D]
    [∀ Y : D, PreservesFiniteColimits (tensorLeft Y)]
    [F.Additive] [F.Linear k] [PreservesFiniteColimits F]

/-- Induction from the generator of the target still supplies a projective
generator when the ambient tensor category is not rigid. -/
theorem finiteOfRightExact :
    letI := imageLeftDual F
    letI := imageRightDual F
    FiniteAbelianCategory k (RelativeCenter F) := by
  let := imageLeftDual F
  let := imageRightDual F
  let p := HopfDouble.finiteRelativeOfRightExact k F
  obtain ⟨X, hx, h⟩ := FiniteAbelianCategory.exists_projective_separator (C := D) k
  let := p.adjunction.map_projective X hx
  exact FiniteAbelianCategory.ofProjectiveSeparator k (p.free.obj X)
    (h.leftAdjoint_obj p.adjunction)

end CatLib.RelativeCenter
