/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:15:54 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Rigid
public import CatLib.TensorCategory.Equivalence.Ribbon
public import CatLib.TensorCategory.Ribbon.Structure

/-! # Invariant ribbons on equivariant objects

A twist preserved by the action lifts to the equivariantization. There
is no finiteness or positivity hypothesis on this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory
set_option backward.isDefEq.respectTransparency false

variable (G : Type*) [Group G] {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [CategoricalGroupAction G C]
    [MonoidalGroupAction G C] [IsBraidedGroupAction G C]
    (r : RibbonStructure C) (h : ∀ g : G, PreservesTwist (act C g) r.θ r.θ)

def invariantTwist : 𝟭 (EquivariantObject G C) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => isoMk (r.θ.app X.obj) (fun g => by
    rw [Iso.app_hom,h g]
    exact r.θ.hom.naturality (X.u g).hom)) (fun f => Hom.ext (r.θ.hom.naturality f.hom))

/-- Reflection along the faithful forgetful functor proves both ribbon identities. -/
def ribbonOfInvariant : RibbonStructure (EquivariantObject G C) :=
  .ofTwist (invariantTwist G r h)
    (IsRibbon.of_preservesTwist (forget G C) (θ := invariantTwist G r h)
      (fun _ => rfl) r.isRibbonTwist)

@[simp] theorem forget_ribbonOfInvariant (X : EquivariantObject G C) :
    (forget G C).map ((ribbonOfInvariant G r h).θ.hom.app X) = r.θ.hom.app X.obj := rfl

end CatLib.EquivariantObject
