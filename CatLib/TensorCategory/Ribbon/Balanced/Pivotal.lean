/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.Ribbon.Balanced.Families

@[expose] public section
/-!
# The pivotal structure of a ribbon category

A twist, composed with the Drinfeld morphism, is a pivotal structure; the compatibility of the
twist with duality makes this structure spherical. It is registered as an instance, so that the
quantum trace and dimension of a ribbon category are those of this structure.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

namespace RibbonCategory

variable [RibbonCategory C]

/-- The isomorphism from an object of a ribbon category to its double dual: the twist, then the
Drinfeld morphism.

-/
noncomputable def pivotalIso (X : C) : X ≅ (Xᘁ)ᘁ :=
  twist X ≪≫ asIso (drinfeldMorphism X)

/-- The pivotal structure of a ribbon category: the twist followed by the Drinfeld morphism.

-/
noncomputable instance pivotalCategory : PivotalStructure C :=
  PivotalStructure.ofComponents
    (RibbonCategory.pivotalIso)
    (fun {X Y} f => by
      simp only [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, Category.assoc]
      rw [twist_naturality_assoc, drinfeldMorphism_naturality])
    (fun X Y => by
      simp only [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, twist_tensor, Category.assoc]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, drinfeldMorphism_tensor,
        BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc]
      simp only [doubleDualTensor, dualIso, doubleDual, Iso.trans_inv, Iso.symm_inv, Category.assoc])

end RibbonCategory

end CatLib.FusionCategory
