/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:29:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Commuting tensor functors

The two tensor inclusions in a product commute. This property survives
postcomposition with any strong monoidal functor, including the functor on
endomorphisms of a relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {A B U V : Type*} [Category* A] [Category* B] [Category* U] [Category* V]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory U] [MonoidalCategory V]

/-- A coherent comparison interchanging the images of two tensor functors. -/
structure CommutingTranslations (L : A ⥤ U) (R : B ⥤ U) [L.Monoidal] [R.Monoidal] where
  swap (a : A) (b : B) : R.obj b ⊗ L.obj a ≅ L.obj a ⊗ R.obj b
  natL {a a' : A} (f : a ⟶ a') (b : B) :
    R.obj b ◁ L.map f ≫ (swap a' b).hom = (swap a b).hom ≫ L.map f ▷ R.obj b
  natR (a : A) {b b' : B} (f : b ⟶ b') :
    R.map f ▷ L.obj a ≫ (swap a b').hom = (swap a b).hom ≫ L.obj a ◁ R.map f
  tensorL (a a' : A) (b : B) :
    R.obj b ◁ μ L a a' ≫ (swap (a ⊗ a') b).hom =
      (crossTests (swap a b) (swap a' b)).hom ≫ μ L a a' ▷ R.obj b
  tensorR (a : A) (b b' : B) :
    μ R b b' ▷ L.obj a ≫ (swap a (b ⊗ b')).hom =
      (crossProduct (swap a b) (swap a b')).hom ≫ L.obj a ◁ μ R b b'
  unitL (b : B) :
    R.obj b ◁ ε L ≫ (swap (𝟙_ _) b).hom = (ρ_ _).hom ≫ (λ_ _).inv ≫ ε L ▷ R.obj b
  unitR (a : A) :
    ε R ▷ L.obj a ≫ (swap a (𝟙_ _)).hom = (λ_ _).hom ≫ (ρ_ _).inv ≫ L.obj a ◁ ε R

namespace CommutingTranslations
variable {L : A ⥤ U} {R : B ⥤ U} [L.Monoidal] [R.Monoidal]
  (t : CommutingTranslations L R) (J : U ⥤ V) [J.Monoidal]

theorem mapNatL {X S T : U} (x : X ⊗ S ≅ S ⊗ X) (y : X ⊗ T ≅ T ⊗ X)
    (f : S ⟶ T) (h : X ◁ f ≫ y.hom = x.hom ≫ f ▷ X) :
    J.obj X ◁ J.map f ≫ (mapCrossing J y).hom =
      (mapCrossing J x).hom ≫ J.map f ▷ J.obj X := by
  simp only [mapCrossing_hom, Category.assoc, μ_natural_right_assoc]
  rw [← J.map_comp_assoc, h, J.map_comp, Category.assoc, δ_natural_left]

theorem mapNatR {X Y S : U} (x : X ⊗ S ≅ S ⊗ X) (y : Y ⊗ S ≅ S ⊗ Y)
    (f : X ⟶ Y) (h : f ▷ S ≫ y.hom = x.hom ≫ S ◁ f) :
    J.map f ▷ J.obj S ≫ (mapCrossing J y).hom =
      (mapCrossing J x).hom ≫ J.obj S ◁ J.map f := by
  simp only [mapCrossing_hom, Category.assoc, μ_natural_left_assoc]
  rw [← J.map_comp_assoc, h, J.map_comp, Category.assoc, δ_natural_right]

/-- A tensor functor transports a commuting pair. -/
def map : CommutingTranslations (L ⋙ J) (R ⋙ J) where
  swap a b := mapCrossing J (t.swap a b)
  natL f b := mapNatL J _ _ _ (t.natL f b)
  natR a {_ _} f := mapNatR J _ _ _ (t.natR a f)
  tensorL a a' b := by
    simp only [Functor.comp_obj, comp_μ, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [mapNatL J _ _ _ (t.tensorL a a' b), ← Category.assoc, mapCrossTests, Category.assoc]
  tensorR a b b' := by
    simp only [Functor.comp_obj, comp_μ, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [mapNatR J _ _ _ (t.tensorR a b b'), ← Category.assoc, mapCrossProduct, Category.assoc]
  unitL b := by
    have h := mapNatL J (ρ_ (R.obj b) ≪≫ (λ_ _).symm) (t.swap _ b) (ε L)
      (by simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using t.unitL b)
    simp only [Functor.comp_obj, comp_ε, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [h]
    simp only [mapCrossing_hom, Iso.trans_hom, Iso.symm_hom, J.map_comp,
      map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id]
    rw [← whiskerLeft_comp_assoc, ε_η, whiskerLeft_id, Category.id_comp]
  unitR a := by
    have h := mapNatR J (λ_ (L.obj a) ≪≫ (ρ_ _).symm) (t.swap a _) (ε R)
      (by simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using t.unitR a)
    simp only [Functor.comp_obj, comp_ε, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [h]
    simp only [mapCrossing_hom, Iso.trans_hom, Iso.symm_hom, J.map_comp,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id]
    rw [← comp_whiskerRight_assoc, ε_η, id_whiskerRight, Category.id_comp]

private theorem sectLμ (X Y : U) :
    μ (Prod.sectL U (𝟙_ V)) X Y = Prod.mkHom (𝟙 _) (λ_ _).hom := rfl

private theorem sectRμ (X Y : V) :
    μ (Prod.sectR (𝟙_ U) V) X Y = Prod.mkHom (λ_ _).hom (𝟙 _) := rfl

private theorem sectLε : ε (Prod.sectL U (𝟙_ V)) = 𝟙 _ := rfl
private theorem sectRε : ε (Prod.sectR (𝟙_ U) V) = 𝟙 _ := rfl

/-- Functors in distinct factors of a product commute by the unitors. -/
def pair (F : A ⥤ U) (G : B ⥤ V) [F.Monoidal] [G.Monoidal] :
    CommutingTranslations (F ⋙ Prod.sectL U (𝟙_ V)) (G ⋙ Prod.sectR (𝟙_ U) V) where
  swap a b := (λ_ (F.obj a) ≪≫ (ρ_ _).symm).prod (ρ_ (G.obj b) ≪≫ (λ_ _).symm)
  natL f b := by apply Prod.ext <;> simp [Prod.sectL, Prod.sectR]
  natR a {_ _} f := by apply Prod.ext <;> simp [Prod.sectL, Prod.sectR]
  tensorL a a' b := by
    rw [comp_μ, sectLμ]
    apply Prod.ext <;> dsimp [crossTests, Prod.sectL, Prod.sectR, Iso.prod, whiskerLeftIso, whiskerRightIso] <;> monoidal
  tensorR a b b' := by
    rw [comp_μ, sectRμ]
    apply Prod.ext <;> dsimp [crossProduct, Prod.sectL, Prod.sectR, Iso.prod, whiskerLeftIso, whiskerRightIso] <;> monoidal
  unitL b := by
    rw [comp_ε, sectLε, Category.id_comp]
    apply Prod.ext <;> dsimp [Prod.sectL, Prod.sectR, Iso.prod, whiskerLeftIso, whiskerRightIso] <;> monoidal
  unitR a := by
    rw [comp_ε, sectRε, Category.id_comp]
    apply Prod.ext <;> dsimp [Prod.sectL, Prod.sectR, Iso.prod, whiskerLeftIso, whiskerRightIso] <;> monoidal

end CommutingTranslations
end CatLib
