/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:47:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningSquare
public import CatLib.CategoryTheory.Monoidal.TensorCoefficient

/-! # The unit equation follows from the tensor equation for a crossing -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTransport.Intertwines
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
set_option backward.isDefEq.respectTransparency false

theorem cancel_right {X A B U V L W : D} [(tensorRight W).Faithful]
    {s : A ⊗ X ≅ X ⊗ U} {t : B ⊗ X ≅ X ⊗ V} (v : L ⊗ X ≅ X ⊗ W)
    {f : A ⟶ B} {g : U ⟶ V}
    (h : Intertwines (stack s v) (stack t v) (f ▷ L) (g ▷ W)) :
    Intertwines s t f g := by
  apply (tensorRight W).map_injective
  apply (cancel_epi ((α_ A L X).hom ≫ A ◁ v.hom ≫ (α_ A X W).inv)).mp
  apply (cancel_mono (α_ X V W).hom).mp
  change (_ ≫ (f ▷ X ≫ t.hom) ▷ W) ≫ _ = (_ ≫ (s.hom ≫ X ◁ g) ▷ W) ≫ _
  unfold Intertwines at h
  dsimp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ v.hom ≫ f ▷ (X ⊗ W)) ⊗≫ t.hom ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      exact (by monoidal : _ = (f ▷ L) ▷ X ≫ _).trans (h.trans (by monoidal))

theorem tensor_unit (F J : C ⥤ D) [F.Monoidal] [J.Monoidal] (X : D)
    (s : ∀ Y, F.obj Y ⊗ X ≅ X ⊗ J.obj Y)
    (nat : ∀ {Y Z} (f : Y ⟶ Z), Intertwines (s Y) (s Z) (F.map f) (J.map f))
    (tensor : ∀ Y Z, Intertwines (s (Y ⊗ Z)) (stack (s Y) (s Z)) (δ F Y Z) (δ J Y Z)) :
    Intertwines (s (𝟙_ C)) (unit X) (η F) (η J) := by
  let : (tensorRight (J.obj (𝟙_ C))).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso D).symm ≪≫ (tensoringRight D).mapIso (Functor.Monoidal.εIso J))
  apply cancel_right (s (𝟙_ C))
  have a := (nat (λ_ (𝟙_ C)).inv).comp (tensor _ _)
  have b := left_unit (s (𝟙_ C))
  unfold Intertwines at a b ⊢
  rw [Functor.OplaxMonoidal.left_unitality F,Functor.OplaxMonoidal.left_unitality J,
    ← assoc,← assoc,comp_whiskerRight,assoc,whiskerLeft_comp,← assoc (s _).hom,← a,assoc] at b
  exact (cancel_epi _).mp b

end CatLib.FactorTransport.Intertwines
