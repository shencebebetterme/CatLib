/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:19:18 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.RecouplingTangentCocycle
public import CatLib.CategoryTheory.Monoidal.ComparisonConstraints

/-!
# Changes of gauge for a general associator

The group of units in the endomorphism algebra of the tensor bifunctor
acts on associators. Transport the monoidal structure along the identity
with this tensorator. No hypothesis on the tensor unit is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- A gauge is an invertible natural transformation of the tensor product. -/
abbrev TensorGauge := (End (curriedTensor C))ˣ

/-- The pentagon equation as a condition on a three-cochain. -/
def Pentagon (a : AssociatorCochain C) : Prop :=
  ∀ W X Y Z, a.atTriple W X Y ▷ Z ≫ a.atTriple W (X ⊗ Y) Z ≫ W ◁ a.atTriple X Y Z =
    a.atTriple (W ⊗ X) Y Z ≫ a.atTriple W X (Y ⊗ Z)

namespace TensorGauge
variable {C} (g : TensorGauge C)

/-- The change of basis on the product of a pair of objects. -/
def component (X Y : C) : X ⊗ Y ≅ X ⊗ Y :=
  ((Aut.unitsEndEquivAut (curriedTensor C) g).asIso.app X).app Y

/-- The tensor isomorphism on the identity functor. -/
def comparison : curriedTensorPre (𝟭 C) ≅ curriedTensorPost (𝟭 C) :=
  (Aut.unitsEndEquivAut (curriedTensor C) g).asIso

/-- The new associator, with a change of basis at each binary vertex. -/
def associator (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  TensorComparison.associator (𝟭 C) g.comparison X Y Z

/-- Transport along the identity with the chosen comparison of units. -/
@[instance_reducible] def transported (ε : 𝟙_ C ≅ 𝟙_ C) : MonoidalCategory C :=
  TensorComparison.monoidalCategory (𝟭 C) ε g.comparison

/-- The associator after change of basis, in the original space of cochains. -/
def cochain : AssociatorCochain C :=
  AssociatorCochain.ofJointNatural (fun X Y Z => (g.associator X Y Z).hom)
    (fun f h p => (g.transported (.refl _)).associator_naturality f h p)

theorem pentagon : Pentagon C g.cochain := (g.transported (.refl _)).pentagon

theorem cochain_apply (X Y Z : C) :
    g.cochain.atTriple X Y Z =
      (g.component (X ⊗ Y) Z).inv ≫ (g.component X Y).inv ▷ Z ≫
        (α_ X Y Z).hom ≫ X ◁ (g.component Y Z).hom ≫ (g.component X (Y ⊗ Z)).hom := by
  change (g.associator X Y Z).hom = _
  change (𝟭 C).map (g.associator X Y Z).hom = _
  simp only [associator, TensorComparison.associator, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  rfl

@[simp] theorem one_apply (X Y Z : C) :
    (1 : TensorGauge C).cochain.atTriple X Y Z = (α_ X Y Z).hom := by
  rw [cochain_apply]
  change 𝟙 _ ≫ 𝟙 _ ▷ Z ≫ _ ≫ X ◁ 𝟙 _ ≫ 𝟙 _ = _
  simp

end TensorGauge
end CatLib.DavydovYetter
