/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:41:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleSection

/-! # Exterior multiplication on pure pairs

In the enveloping category the second factor is in reversed tensor order.
Restricting the comparison for exterior multiplication to pairs of the form
`(X, 𝟙)` constructs the tensor comparison needed by the left inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

/-- Multiplication of pairs, with the second tensor product reversed. -/
def envelopingProduct (C : Type*) [Category* C] [MonoidalCategory C] :
    (C × C) × (C × C) ⥤ C × C :=
  ((CategoryTheory.Prod.fst C C).prod (CategoryTheory.Prod.fst C C) ⋙ tensor C).prod'
    ((CategoryTheory.Prod.snd C C).prod (CategoryTheory.Prod.snd C C) ⋙ CategoryTheory.Prod.swap C C ⋙ tensor C)

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
    (J : C × C ⥤ E) (m : J.prod J ⋙ tensor E ≅ envelopingProduct C ⋙ J)
local notation "L" => Prod.sectL C (𝟙_ C) ⋙ J

/-- The exterior tensor comparison evaluated on the left inclusion. -/
def leftTensorIso : (L).prod (L) ⋙ tensor E ≅ tensor C ⋙ (L) :=
  NatIso.ofComponents (fun p => m.app ((p.1, 𝟙_ C), (p.2, 𝟙_ C)) ≪≫
    J.mapIso ((Iso.refl (p.1 ⊗ p.2)).prod (λ_ (𝟙_ C)))) (by
    intro X Y f
    let a := (f.1 ×ₘ 𝟙 (𝟙_ C)) ×ₘ (f.2 ×ₘ 𝟙 (𝟙_ C))
    change (J.prod J ⋙ tensor E).map a ≫ m.hom.app _ ≫
        J.map (𝟙 _ ×ₘ (λ_ (𝟙_ C)).hom) =
      (m.hom.app _ ≫ J.map (𝟙 _ ×ₘ (λ_ (𝟙_ C)).hom)) ≫ J.map ((f.1 ⊗ₘ f.2) ×ₘ 𝟙 _)
    rw [← Category.assoc, m.hom.naturality, Category.assoc, Category.assoc]
    congr 1
    change J.map (((f.1 ⊗ₘ f.2) ×ₘ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)))) ≫ J.map _ =
      J.map _ ≫ J.map _
    rw [← J.map_comp, ← J.map_comp, id_tensorHom, whiskerLeft_id]
    congr 1
    ext <;> simp)

end CatLib.HopfBimodule
