/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Pivotal

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-!
# The induced pivotal structure on the Drinfeld centre

Let `C` be a pivotal category: a rigid monoidal category with a pivotal structure `a`, a family
of isomorphisms `a X : X ≅ Xᘁᘁ` that is natural in `X` and compatible with the tensor product.
The Drinfeld centre `Z(C)` is rigid: the dual of an object `(Z, γ)` is the dual of `Z` with the
dual half-braiding, so the double dual of `(Z, γ)` lies over the double dual of `Z`.  The
induced pivotal structure on `Z(C)` assigns to `(Z, γ)` the isomorphism `a Z`, which is a
morphism of the centre from `(Z, γ)` to its double dual.

## Main definition

* `CatLib.TensorCategory.Center.inducedPivotal C`: the induced pivotal structure on the Drinfeld
  centre of the pivotal category `C`.
-/

noncomputable section

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory

universe v u

/-- The *induced pivotal structure* on the Drinfeld centre `Z(C)` of a pivotal category `C`, a
rigid monoidal category with a pivotal structure `a`.  It assigns to each object `(Z, γ)` of the
centre the isomorphism from `(Z, γ)` to its double dual in the centre whose underlying morphism
of `C` is the pivot `a Z : Z ≅ Zᘁᘁ` of the underlying object.  Here the dual of `(Z, γ)` is the
dual of `Z` with the dual half-braiding, and the double dual is the dual of that, so it lies
over `Zᘁᘁ`; the morphism `a Z` commutes with the half-braidings of `(Z, γ)` and of its double
dual, which makes it a morphism of the centre.  The family is natural and compatible with the
tensor product of the centre, so the centre with it is a pivotal category.

Convention: duals are Mathlib's right duals, the left duals of the source, and the half-braiding of an object `Z` of the centre is stored as isomorphisms `Z ⊗ X ≅ X ⊗ Z`, the side that the source leaves free.

See more: egno-tensor-categories p.180
See more: egno-tensor-categories p.180 -/
instance inducedPivotal (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [PivotalStructure C] : PivotalStructure (Center C) :=
  PivotalStructure.ofComponents
    (fun Z =>
      { hom := Center.Hom.mk (ChosenPivotal.pivotalIso ((Center.forget C).obj Z)).hom (pivotalIso_hom_comm Z)
        inv := Center.Hom.mk (ChosenPivotal.pivotalIso ((Center.forget C).obj Z)).inv (pivotalIso_inv_comm Z)
        hom_inv_id := (Center.forget _).map_injective (ChosenPivotal.pivotalIso ((Center.forget C).obj Z)).hom_inv_id
        inv_hom_id := (Center.forget _).map_injective (ChosenPivotal.pivotalIso ((Center.forget C).obj Z)).inv_hom_id })
    (fun f => (Center.forget _).map_injective (by
        rw [Functor.map_comp, Functor.map_comp, forget_map_rightAdjointMate,
          forget_map_rightAdjointMate]
        exact ChosenPivotal.pivotalIso_naturality ((Center.forget C).map f)))
    (fun X Y => (Center.forget _).map_injective (by
        rw [Functor.map_comp, forget_map_doubleDualTensorHom, forget_map_tensorHom]
        exact ChosenPivotal.pivotalIso_tensor ((Center.forget C).obj X) ((Center.forget C).obj Y)))

end Center

end CatLib.TensorCategory
