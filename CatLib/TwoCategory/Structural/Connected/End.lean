/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:23:15 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Reconstruction

/-! # The loop comparison is monoidally right translation

The unit comparison of the reconstruction and right translation is
the inverse right unitor at each incoming arrow. Both tensorators
have component the associator for horizontal composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Component
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,max v w} B] (k : Type t) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (G : B)
local instance multi : MultifusionCategory k (EndMonoidal G) := endMultifusion k G

/-- The restriction of reconstruction to the endomorphisms of its basepoint. -/
def endComparison : EndMonoidal G ⥤ EndMonoidal (ModCat.regular k (EndMonoidal G)) :=
  Gray.onEnd (comparison k G) (base G)

instance : (endComparison k G).Monoidal :=
  inferInstanceAs (Gray.onEnd (comparison k G) (base G)).Monoidal

instance : (endComparison k G).IsEquivalence :=
  inferInstanceAs ((comparison k G).mapFunctor (base G) (base G)).IsEquivalence

instance : (endComparison k G).Additive :=
  inferInstanceAs (Comparison.onHom G k G G).Additive

instance : (endComparison k G).Linear k :=
  inferInstanceAs ((Comparison.onHom G k G G).Linear k)

/-- The identity comparison expressed in the regular module. -/
def translationIso : endComparison k G ≅ (ModCat.regularEnd k (EndMonoidal G)).functor :=
  comparisonEnd k G

/-- After the identity comparisons on underlying functors, the two
unitors and the two tensorators coincide. -/
instance comparisonEndMonoidal : (translationIso k G).hom.IsMonoidal where
  unit := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    refine funext fun (m : G ⟶ G) => ?_
    change ((ρ_ m).inv ≫ m ◁ 𝟙 (𝟙 G)) ≫ 𝟙 _ = (ρ_ m).inv
    rw [whiskerLeft_id, Category.comp_id, Category.comp_id]
  tensor f g := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    refine funext fun (m : G ⟶ G) => ?_
    change G ⟶ G at f g
    change ((α_ m f g).hom ≫ m ◁ 𝟙 (f ≫ g)) ≫ 𝟙 _ =
      (𝟙 (m ≫ f) ▷ g ≫ 𝟙 _) ≫ (α_ m f g).hom
    rw [whiskerLeft_id, id_whiskerRight]
    simp

end CatLib.TwoCategory.Component
