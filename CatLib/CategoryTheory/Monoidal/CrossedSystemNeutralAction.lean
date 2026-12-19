/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:10:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemTranslations

/-! # Neutral multiplication as a tensor functor into right translations -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 1200000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

omit [MonoidalLinear k D] in
theorem prepend_map (V : D) (g : G) {A B : D} (u : A ⟶ B) :
    (S.prepend V).map ((S.tag g).map u) = (S.tag g).map (V ◁ u) := fold_map _ _

omit [MonoidalLinear k D] in
theorem shift_map (g h : G) {A B : D} (u : A ⟶ B) :
    (S.shift g).map ((S.tag h).map u) = (S.tag (g*h)).map ((S.data.R g h).map u) :=
  fold_map _ _

def preMap {V W : D} (f : V ⟶ W) : S.neutralOp V ⟶ S.neutralOp W where
  app := {
    app := fun X => (S.tag (S.degree X)).map (f ▷ (show S.Pairs from X).obj)
    naturality := by
      apply S.natural_by_degree (F := S.prepend V) (T := S.prepend W)
      intro g A B u
      rw [prepend_map,prepend_map]
      change _ ≫ (S.tag g).map (f ▷ B) = (S.tag g).map (f ▷ A) ≫ _
      rw [← Functor.map_comp,← Functor.map_comp,whisker_exchange] }
  compat := by
    rintro ⟨g,A⟩ ⟨h,B⟩
    let T := (S.data.R g h).obj B
    change (S.tag (g*h)).map (f ▷ (A ⊗ T)) ≫ (S.tag (g*h)).map (α_ W A T).inv =
      (S.tag (g*h)).map (α_ V A T).inv ≫ S.products.map ((S.tag g).map (f ▷ A)) ((S.tag h).map (𝟙 B))
    rw [S.products_map,← Functor.map_comp,← Functor.map_comp]
    simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id,associator_inv_naturality_left]
    rfl

def neutralAction : D ⥤ RightTranslation S.Part where
  obj := S.neutralOp
  map := S.preMap
  map_id V := RightTranslation.ext fun X => by
    change (S.tag _).map (𝟙 V ▷ _) = 𝟙 _
    rw [id_whiskerRight,CategoryTheory.Functor.map_id]
  map_comp f r := RightTranslation.ext fun X => by
    change (S.tag (S.degree X)).map ((f ≫ r) ▷ (show S.Pairs from X).obj) =
      (S.tag _).map (f ▷ _) ≫ (S.tag _).map (r ▷ _)
    rw [comp_whiskerRight,Functor.map_comp]

def preUnit : S.neutralOp (𝟙_ D) ≅ 𝟙_ (RightTranslation S.Part) :=
  RightTranslation.iso (NatIso.ofComponents
    (fun X => (S.tag (S.degree X)).mapIso (λ_ (show S.Pairs from X).obj)) (by
      apply S.natural_by_degree (F := S.prepend (𝟙_ D)) (T := 𝟭 _)
      intro g A B u
      change _ ≫ (S.tag g).map (λ_ B).hom = (S.tag g).map (λ_ A).hom ≫ (S.tag g).map u
      rw [prepend_map,← Functor.map_comp,← Functor.map_comp,leftUnitor_naturality])) (by
    rintro ⟨g,A⟩ ⟨h,B⟩
    let T := (S.data.R g h).obj B
    change (S.tag (g*h)).map (λ_ (A ⊗ T)).hom ≫ 𝟙 _ =
      (S.tag (g*h)).map (α_ _ A T).inv ≫
        S.products.map ((S.tag g).map (λ_ A).hom) ((S.tag h).map (𝟙 B))
    rw [comp_id,S.products_map,← Functor.map_comp]
    simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id,leftUnitor_tensor_hom]
    rfl)

def preTensor (V W : D) : S.neutralOp (V ⊗ W) ≅ S.neutralOp V ⊗ S.neutralOp W :=
  RightTranslation.iso (NatIso.ofComponents
    (fun X => (S.tag (S.degree X)).mapIso (α_ V W (show S.Pairs from X).obj)) (by
      apply S.natural_by_degree (F := S.prepend (V ⊗ W)) (T := S.prepend W ⋙ S.prepend V)
      intro g A B f
      change _ ≫ (S.tag g).map (α_ V W B).hom = (S.tag g).map (α_ V W A).hom ≫ _
      rw [Functor.comp_map,prepend_map,prepend_map,prepend_map,← Functor.map_comp,
        ← Functor.map_comp,associator_naturality_right])) (by
    rintro ⟨g,A⟩ ⟨h,B⟩
    let T := (S.data.R g h).obj B
    change (S.tag (g*h)).map (α_ V W (A ⊗ T)).hom ≫
        (S.prepend V).map ((S.tag (g*h)).map (α_ W A T).inv) ≫
          (S.tag (g*h)).map (α_ V (W ⊗ A) T).inv =
      (S.tag (g*h)).map (α_ _ A T).inv ≫
        S.products.map ((S.tag g).map (α_ V W A).hom) ((S.tag h).map (𝟙 B))
    rw [S.products_map,prepend_map]
    simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id,← Functor.map_comp]
    congr 1
    monoidal)

instance : S.neutralAction.Monoidal :=
  (coreMonoidalOfAssociativity S.neutralAction S.preUnit.symm
    (fun X Y => (S.preTensor X Y).symm)
    (by
      intro X Y Z W f r
      apply RightTranslation.ext
      rintro ⟨g,A⟩
      change ((S.tag g).map (f ▷ (Z ⊗ A)) ≫
          (S.prepend Y).map ((S.tag g).map (r ▷ A))) ≫ (S.tag g).map (α_ Y W A).inv =
        (S.tag g).map (α_ X Z A).inv ≫ (S.tag g).map ((f ⊗ₘ r) ▷ A)
      rw [prepend_map]
      simp only [← Functor.map_comp,← MonoidalCategory.tensorHom_def]
      exact congrArg (S.tag g).map (by simpa using associator_inv_naturality f r (𝟙 A)))
    (by
      intro X Y Z
      apply RightTranslation.ext
      rintro ⟨g,A⟩
      change (S.tag g).map (α_ X Y (Z ⊗ A)).inv ≫ (S.tag g).map (α_ (X ⊗ Y) Z A).inv ≫
          (S.tag g).map ((α_ X Y Z).hom ▷ A) =
        𝟙 _ ≫ (S.prepend X).map ((S.tag g).map (α_ Y Z A).inv) ≫
          (S.tag g).map (α_ X (Y ⊗ Z) A).inv
      rw [id_comp,prepend_map]
      simp only [← Functor.map_comp]
      congr 1
      monoidal)).toMonoidal

end CatLib.CrossedSystem.LinearData
