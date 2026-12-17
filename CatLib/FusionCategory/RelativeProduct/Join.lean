/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:44:13 +08:00
-/
module

public import CatLib.FusionCategory.RelativeProduct.PairMaps
public import CatLib.FusionCategory.RelativeProduct.Density

/-! # A join as a relative Deligne product

For full fusion subcategories `S,T` of a braided fusion category,
multiplication exhibits `S ⊠_{S ∩ T} T ≃ S ∨ T`. The exterior bifunctor
uses the ambient associator for its balancing. Its universal property
includes all balanced natural transformations and all linear abelian
target categories in the chosen universes.

Compare the subcategory product formula in Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories*, §8.21, and the balanced universal property in
Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, Definitions 3.1–3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]

section Fusion
variable [FusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)
local notation "U" => balancedTensor S T

/-- Multiplication into the join is separately right exact and linear. -/
theorem balancedTensor_rightExact :
    rightExactBilinear k S.Category T.Category (S ⊔ T).Category (U).toFunctor := by
  let (V : S.Category) := FusionCategory.projective k V
  let (V : T.Category) := FusionCategory.projective k V
  constructor
  · intro Y
    let F := Prod.sectL S.Category Y ⋙ (U).toFunctor
    let : F.Additive := ⟨by
      intro X W f g
      apply (S ⊔ T).property.hom_ext
      change ((f.hom + g.hom) ⊗ₘ 𝟙 Y.obj) = (f.hom ⊗ₘ 𝟙 Y.obj) + (g.hom ⊗ₘ 𝟙 Y.obj)
      simp⟩
    refine ⟨(exact_of_all_projective F).2,⟨?_⟩⟩
    intro X W f c
    apply (S ⊔ T).property.hom_ext
    change ((c • f.hom) ⊗ₘ 𝟙 Y.obj) = c • (f.hom ⊗ₘ 𝟙 Y.obj)
    simp
  · intro X
    let F := Prod.sectR X T.Category ⋙ (U).toFunctor
    let : F.Additive := ⟨by
      intro Y W f g
      apply (S ⊔ T).property.hom_ext
      change (𝟙 X.obj ⊗ₘ (f.hom + g.hom)) = (𝟙 X.obj ⊗ₘ f.hom) + (𝟙 X.obj ⊗ₘ g.hom)
      simp⟩
    refine ⟨(exact_of_all_projective F).2,⟨?_⟩⟩
    intro Y W f c
    apply (S ⊔ T).property.hom_ext
    change (𝟙 X.obj ⊗ₘ (c • f.hom)) = c • (𝟙 X.obj ⊗ₘ f.hom)
    simp

/-- In any fusion category the same result holds provided that every object
of the join is a summand of some `m ⊗ n` in this order. -/
def relativeProductOfDense (dense : ∀ W : (S ⊔ T).Category,
    ∃ x : S.Category × T.Category, Nonempty (Retract W ((U).toFunctor.obj x))) :
    RelativeDeligneTensorProduct.{v,u} (C := (S ⊓ T).Category) (M := S.Category)
      (N := T.Category) (P := (S ⊔ T).Category) k := by
  letI (V : (S ⊔ T).Category) := FusionCategory.projective k V
  exact RelativeDeligneTensorProduct.ofPairMaps ⟨U,S.balancedTensor_rightExact T⟩ dense
    (fun _ _ _ _ B => ⟨Intersection.pairMaps B⟩)
    (fun _ _ _ _ _ _ α _ _ a => Intersection.naturality α a)

end Fusion

variable [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

/-- The relative Deligne product of the two fusion subcategories over their
intersection is the fusion subcategory that they generate. -/
def relativeProduct : RelativeDeligneTensorProduct.{v,u} (C := (S ⊓ T).Category)
    (M := S.Category) (N := T.Category) (P := (S ⊔ T).Category) k :=
  S.relativeProductOfDense T (fun W => by
    obtain ⟨A,B,ha,hb,⟨t⟩⟩ := (S.property_sup_iff_retract T W.obj).mp W.property
    exact ⟨(⟨A,ha⟩,⟨B,hb⟩),⟨⟨(S ⊔ T).property.homMk t.i, (S ⊔ T).property.homMk t.r,
      (S ⊔ T).property.hom_ext t.retract⟩⟩⟩)

/-- The universal exterior product is literally tensor multiplication on objects. -/
@[simp] theorem relativeProduct_obj (m : S.Category) (n : T.Category) :
    ((S.relativeProduct.{v,u} T).tensor.obj.toFunctor.obj (m,n)).obj = m.obj ⊗ n.obj := rfl

end CatLib.ClosedSimpleClasses
