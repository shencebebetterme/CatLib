/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DrinfeldCenter.PivotalCategory.
-/
module
public import CatLib.TensorCategory.Center.PivotalCategory
public import CatLib.TensorCategory.PivotalTwistBalanced.Properties
public import CatLib.TensorCategory.TwistPivotal

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-! # Traces and dimensions of the Drinfeld centre of a pivotal category -/

noncomputable section

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalStructure C]

/-- The forgetful functor sends the pivotal isomorphism of an object of the centre to the
pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_hom (X : Center C) :
    (Center.forget C).map (ChosenPivotal.pivotalIso X).hom =
      (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).hom :=
  rfl

/-- The forgetful functor sends the inverse pivotal isomorphism of an object of the centre to
the inverse pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_inv (X : Center C) :
    (Center.forget C).map (ChosenPivotal.pivotalIso X).inv =
      (ChosenPivotal.pivotalIso ((Center.forget C).obj X)).inv :=
  rfl

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The scalar trace of an endomorphism of the centre is the scalar trace of the underlying
endomorphism. -/
theorem scalarTrace_eq_forget {X : Center C} (f : X ⟶ X) :
    ChosenPivotal.scalarRightTrace k f = ChosenPivotal.scalarRightTrace k ((Center.forget C).map f) := by
  rw [ChosenPivotal.scalarRightTrace, ← endScalar_forget_map, forget_map_leftTrace]
  rfl

end Linear

end Center

end CatLib.TensorCategory
