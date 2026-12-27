/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Pivotal
public import CatLib.FusionCategory.Center.Pivotal

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-! # The induced pivotal structure on the Drinfeld center

The instance uses the canonical lift along the forgetful functor. Its
underlying components determine the entire pivotal structure (EGNO p. 180).
-/

noncomputable section
namespace CatLib.TensorCategory.Center
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The forgetful functor preserves the inverse comparison for double duals. -/
theorem forget_map_doubleDualTensorHom (X Y : Center C) :
    (Center.forget C).map ((doubleDualTensor X Y).inv) =
      (doubleDualTensor ((Center.forget C).obj X) ((Center.forget C).obj Y)).inv := by
  apply Iso.inv_ext'
  change (doubleDualTensor X.1 Y.1).hom ≫ (doubleDualTensor X Y).inv.f = _
  rw [← FusionCenter.centerDoubleDualTensor_hom, ← Center.comp_f, Iso.hom_inv_id]
  rfl

/-- The ambient pivot lifts along the canonical right duals of the center. -/
instance inducedPivotal (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]
    [p : PivotalStructure C] : PivotalStructure (Center C) :=
  FusionCenter.centerPivotal p

/-- The forgetful functor detects the induced pivot. In particular the twist
specified via the underlying components in R505 is the canonical one. -/
theorem eq_centerPivotal
    (p : PivotalStructure C) (q : PivotalStructure (Center C))
    (h : ∀ X : Center C, (Center.forget C).map (q.iso.hom.app X) = p.iso.hom.app X.1) :
    q = FusionCenter.centerPivotal p := by
  have e : q.iso = (FusionCenter.centerPivotal p).iso :=
    Iso.ext (NatTrans.ext (funext fun X => (Center.forget C).map_injective (h X)))
  cases q
  cases e
  rfl

end CatLib.TensorCategory.Center
