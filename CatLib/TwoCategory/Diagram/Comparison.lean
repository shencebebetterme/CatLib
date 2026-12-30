/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:20:54 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Postcomposition

/-! # Comparing diagrams across a biequivalence

A left pseudoinverse suffices for reflecting pseudonatural equivalence
between diagrams of any bicategorical shape. Restricting the comparison
of a composite with the identity retains its specified components.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
variable {J A B : Type*} [Bicategory J] [Bicategory A] [Bicategory B]
  {F : A ⥤ᵖ B} {G : B ⥤ᵖ A}

/-- Restrict a comparison to a diagram, keeping its components unchanged. -/
def restrictComparison (T : J ⥤ᵖ A) (η : F.comp G ⟶ Pseudofunctor.id A) :
    (T.comp F).comp G ⟶ T where
  app a := η.app (T.obj a)
  naturality f := η.naturality (T.map f)
  naturality_naturality w := η.naturality_naturality (T.map₂ w)
  naturality_id a := by
    have h := (Morita.restrictTrans T η).naturality_id a
    change _ ≫ _ ◁ ((T.mapId a).hom ≫ 𝟙 _) =
      (G.map₂ (F.map₂ (T.mapId a).hom) ≫ G.map₂ (F.mapId _).hom ≫
        (G.mapId _).hom) ▷ _ ≫ _ ≫ _ at h
    rw [Category.comp_id, ← Category.assoc (G.map₂ _) (G.map₂ _), ← G.map₂_comp] at h
    exact h
  naturality_comp f g := by
    have h := (Morita.restrictTrans T η).naturality_comp f g
    change _ ≫ _ ◁ ((T.mapComp f g).hom ≫ 𝟙 _) =
      (G.map₂ (F.map₂ (T.mapComp f g).hom) ≫ G.map₂ (F.mapComp _ _).hom ≫
        (G.mapComp _ _).hom) ▷ _ ≫ _ at h
    rw [Category.comp_id, ← Category.assoc (G.map₂ _) (G.map₂ _), ← G.map₂_comp] at h
    exact h

/-- Restrict an equivalence to the composite on a fixed diagram. -/
theorem retract (T : J ⥤ᵖ A) (e : Bicategory.Equivalence (F.comp G) (Pseudofunctor.id A)) :
    Nonempty (Bicategory.Equivalence ((T.comp F).comp G) T) :=
  StrongTrans.equivalent_of_app (restrictComparison T e.hom)
    (fun a => (e.appEquivalence (T.obj a)).isEquivalence)

variable {T U : J ⥤ᵖ A}

/-- Equivalent images detect equivalent diagrams whenever the target
change admits a left pseudoinverse. -/
theorem reflect (e : Bicategory.Equivalence (F.comp G) (Pseudofunctor.id A))
    (d : Bicategory.Equivalence (T.comp F) (U.comp F)) :
    Nonempty (Bicategory.Equivalence T U) :=
  ⟨chain (reverse (retract T e).some) (chain (mapEquivalence (post G J) d) (retract U e).some)⟩

end CatLib.TwoCategory.Diagram
