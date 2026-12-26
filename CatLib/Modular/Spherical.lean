/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SphericalDimension

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Pre-modular and modular categories -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]

noncomputable instance [Limits.HasZeroMorphisms C] : DecidableEq (SimpleClass C) :=
  Classical.decEq _

noncomputable instance [Limits.HasZeroMorphisms C] [Finite (SimpleClass C)] :
    Fintype (SimpleClass C) :=
  Fintype.ofFinite _

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [HasScalarEnd k (𝟙_ C)]

section Pivotal

variable [RightRigidCategory C] [PivotalStructure C]

variable [BraidedCategory C]

/-- The trace of the double braiding of two objects as a scalar: the invariant of the Hopf link
whose components are coloured by `X` and `Y`.

-/
noncomputable def hopfLinkScalar (X Y : C) : k :=
  endScalar k (ChosenPivotal.leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom))

variable (C) in
/-- The S-matrix: rows and columns are indexed by the classes of simple objects, and the entry at
two classes is the trace of the double braiding of their representatives.

-/
noncomputable def sMatrix : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun s t => hopfLinkScalar k s.rep t.rep

end Pivotal

section Ribbon

variable [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]

/-- The scalar by which the twist acts on an object with scalar endomorphisms, for example on a
simple object over an algebraically closed field.

-/
noncomputable def twistScalar (X : C) [HasScalarEnd k X] : k :=
  endScalar k (RibbonCategory.twist X).hom

variable (C) [∀ s : SimpleClass C, HasScalarEnd k s.rep]

variable [Finite (SimpleClass C)]

end Ribbon

end CatLib.FusionCategory

namespace CatLib.FusionCategory

universe w v u

/-- A modular category: a pre-modular category (a fusion category with a ribbon structure) whose
S-matrix is invertible.

-/
class IsModularCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C] : Prop
    extends IsFusionCategory k C where
  /-- The S-matrix is invertible. -/
  isUnit_sMatrix : ∀ [Finite (SimpleClass C)], IsUnit (sMatrix k C)

end CatLib.FusionCategory
