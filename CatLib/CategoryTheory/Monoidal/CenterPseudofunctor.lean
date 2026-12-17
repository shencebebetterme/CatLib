/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:41:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Coherence of transport on Drinfeld centers

The center functor of a tensor equivalence has specified crossings on its image.
Monoidal isomorphisms of equivalences lift with the original components. Transport
along two successive equivalences agrees with transport along their composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeCenter RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

@[simp] theorem mapEquivalence_crossing (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
    (Z : Center C) (X : C) :
    (((mapEquivalence F).obj Z).2.β (F.obj X)).hom =
      μ F Z.1 X ≫ F.map (Z.2.β X).hom ≫ δ F X Z.1 := by
  change (extendedCrossing F (ofTensorFunctor F Z)).hom.app (F.obj X) = _
  rw [extendedCrossing_image]
  rfl

/-- A monoidal isomorphism transports the half-braiding as well as its carrier. -/
def mapEquivalenceIso {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] [F.IsEquivalence]
    [G.IsEquivalence] (e : F ≅ G) [e.hom.IsMonoidal] : mapEquivalence F ≅ mapEquivalence G :=
  NatIso.ofComponents (fun Z => Center.isoMk ⟨e.hom.app Z.1,
    comm_of_image F (X := (mapEquivalence F).obj Z) (Y := (mapEquivalence G).obj Z)
      (e.hom.app Z.1) (fun X => by
        let W := (mapEquivalence G).obj Z
        apply (cancel_mono ((e.hom.app X) ▷ G.obj Z.1)).mp
        erw [Category.assoc, ← W.2.naturality (e.hom.app X)]
        erw [← Category.assoc, ← tensorHom_def, Category.assoc,
          ← tensorHom_def']
        dsimp only [W]
        rw [mapEquivalence_crossing, mapEquivalence_crossing]
        apply (cancel_mono (μ G X Z.1)).mp
        simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
        rw [← Category.assoc, ← NatTrans.IsMonoidal.tensor,
          Category.assoc, ← e.hom.naturality]
        rw [← NatTrans.IsMonoidal.tensor, ← Category.assoc (δ F X Z.1)]
        simp)⟩) (fun f => Center.ext _ _ (e.hom.naturality f.f))

/-- Successive transport has the composite carrier, with identity comparison. -/
def mapEquivalenceComp (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal]
    [F.IsEquivalence] [G.IsEquivalence] :
    mapEquivalence F ⋙ mapEquivalence G ≅ mapEquivalence (F ⋙ G) :=
  NatIso.ofComponents (fun Z => Center.isoMk ⟨𝟙 _,
    comm_of_image (F ⋙ G) (X := (mapEquivalence G).obj ((mapEquivalence F).obj Z))
      (Y := (mapEquivalence (F ⋙ G)).obj Z) (𝟙 _) (fun X => by
        simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
        rw [mapEquivalence_crossing]
        change _ = (((mapEquivalence G).obj ((mapEquivalence F).obj Z)).2.β (G.obj (F.obj X))).hom
        rw [mapEquivalence_crossing, mapEquivalence_crossing]
        simp [Category.assoc]; rfl)⟩) (fun f => Center.ext _ _ (by apply Category.comp_id _ |>.trans; exact (Category.id_comp _).symm))

/-- Transport along the identity equivalence leaves a central object unchanged. -/
def mapEquivalenceId : mapEquivalence (𝟭 C) ≅ 𝟭 (Center C) :=
  NatIso.ofComponents (fun Z => Center.isoMk ⟨𝟙 _, fun X => by
    change 𝟙 Z.1 ▷ X ≫ (Z.2.β X).hom = (((mapEquivalence (𝟭 C)).obj Z).2.β ((𝟭 C).obj X)).hom ≫ X ◁ 𝟙 _
    rw [mapEquivalence_crossing]
    simp⟩) (fun f => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

end CatLib.FusionCenter
