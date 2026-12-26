/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Ribbon.Properties
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.FDRep
public import CatLib.TensorCategory.LengthFunction
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.Vec.Properties
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # The trivial twist of a symmetric category, and of vector spaces -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Module

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the identity automorphism of the identity functor is a
twist. -/
theorem isTwist_refl_of_symmetric : IsTwist (Iso.refl (𝟭 C)) := by
  intro X Y
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, doubleBraiding, Iso.trans_hom, SymmetricCategory.symmetry]

variable [RightRigidCategory C]

/-- In a symmetric monoidal category with duals the identity automorphism of the identity
functor is a ribbon structure. -/
theorem isRibbon_refl_of_symmetric : IsRibbon (Iso.refl (𝟭 C)) :=
  ⟨isTwist_refl_of_symmetric, fun X => by
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    exact rightAdjointMate_id⟩

end Symmetric

end CatLib.TensorCategory
