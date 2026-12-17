/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:45:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallTwist
public import CatLib.FusionCategory.Frobenius.ReverseProductTwist

/-! # Sliding twists across invariant tensors

A ribbon twist has the same action on the two sides of any invariant
tensor. The property is preserved by inversion, linear tensor products,
additive envelopes and passage to a fully faithful braided model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

def Slides (t : BraidingTwist C) : Prop :=
  ∀ (X Y : C) (v : 𝟙_ C ⟶ X ⊗ Y), v ≫ t.θ.hom.app X ▷ Y = v ≫ X ◁ t.θ.hom.app Y

theorem ribbon_slides [RigidCategory C] (r : RibbonStructure C) : Slides r.toBraidingTwist := by
  intro X Y v
  let f := (ρ_ (Xᘁ : C)).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm v
  have hf : η_ X (Xᘁ) ≫ X ◁ f = v := by
    apply (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y).symm.injective
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    exact Iso.hom_inv_id_assoc _ _
  have ht : f ≫ r.θ.hom.app Y = r.θ.hom.app (Xᘁ : C) ≫ f := r.θ.hom.naturality f
  have he : η_ X (Xᘁ) ≫ X ◁ r.θ.hom.app (Xᘁ : C) =
      η_ X (Xᘁ) ≫ r.θ.hom.app X ▷ (Xᘁ : C) := by
    rw [← r.ribbon X]
    exact coevaluation_comp_rightAdjointMate _
  rw [← hf, Category.assoc, Category.assoc, whisker_exchange, ← whiskerLeft_comp, ht]
  rw [whiskerLeft_comp X (r.θ.hom.app (Xᘁ : C)), ← Category.assoc, ← Category.assoc, he]
  rfl

theorem Slides.reverse {t : BraidingTwist C} (h : Slides t) :
    @Slides C _ _ (reverseBraiding C) (FullFiber.reverseTwist t) := by
  intro X Y v
  change v ≫ t.θ.inv.app X ▷ Y = v ≫ X ◁ t.θ.inv.app Y
  have e := h X Y (v ≫ t.θ.inv.app X ▷ Y ≫ X ◁ t.θ.inv.app Y)
  simp only [Category.assoc] at e
  rw [whisker_exchange, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app] at e
  simp only [Functor.id_obj, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at e
  exact e.symm

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (G : D ⥤ C) [G.Full] [G.Faithful] [G.Braided]

theorem pulled_slides {t : BraidingTwist C} (h : Slides t) : Slides (pulledTwist G t) := by
  intro X Y v
  apply G.map_injective
  apply (cancel_epi (ε G)).mp
  let i := Functor.Monoidal.μIso G X Y
  apply (cancel_mono i.inv).mp
  have he := h (G.obj X) (G.obj Y) (ε G ≫ G.map v ≫ i.inv)
  have w (Z : D) : G.map ((pulledTwist G t).θ.hom.app Z) = t.θ.hom.app (G.obj Z) :=
    G.map_preimage _
  rw [G.map_comp, G.map_comp]
  have l : G.map ((pulledTwist G t).θ.hom.app X ▷ Y) ≫ i.inv =
      i.inv ≫ t.θ.hom.app (G.obj X) ▷ G.obj Y := by
    apply (cancel_epi i.hom).mp
    rw [Iso.hom_inv_id_assoc]
    change μ G X Y ≫ _ ≫ _ = _
    rw [← μ_natural_left_assoc, w]
    erw [show μ G X Y = i.hom from rfl, Iso.hom_inv_id, Category.comp_id]
  have r : G.map (X ◁ (pulledTwist G t).θ.hom.app Y) ≫ i.inv =
      i.inv ≫ G.obj X ◁ t.θ.hom.app (G.obj Y) := by
    apply (cancel_epi i.hom).mp
    rw [Iso.hom_inv_id_assoc]
    change μ G X Y ≫ _ ≫ _ = _
    rw [← μ_natural_right_assoc, w]
    erw [show μ G X Y = i.hom from rfl, Iso.hom_inv_id, Category.comp_id]
  simpa only [Category.assoc, l, r] using he

end
end CatLib.Frobenius
