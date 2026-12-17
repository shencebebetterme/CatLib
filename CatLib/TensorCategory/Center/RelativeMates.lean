/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:59:05 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeTensor

/-! # Pointwise formulas for the two relative-end bijections

The first mate is computed in the ambient category. For the second,
the coevaluation comes from shifting a test object in the subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory


omit [RigidCategory D] in
/-- Tensoring a mate on the right commutes with subsequent evaluation. -/
private theorem tensor_mate {T U A B X W : D} [ExactPairing T U]
    (g : A ⟶ T ⊗ B) (e : B ⊗ X ⟶ W) :
    (α_ U A X).inv ≫ ((tensorLeftHomEquiv A T U B).symm g) ▷ X ≫ e =
      (tensorLeftHomEquiv (A ⊗ X) T U W).symm (g ▷ X ≫ (α_ T B X).hom ≫ T ◁ e) := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ (U ◁ g) ▷ X ⊗≫ (ε_ T U ▷ (B ⊗ X) ≫ (𝟙_ D) ◁ e) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [RigidCategory D] in
/-- Passing the right factor across the Hom and then through the shift
adjunction cancels the cup and cap of the exact pairing. -/
private theorem shift_mate {T U A B X W : D} [ExactPairing U T]
    (g : A ⟶ B ⊗ T) (e : B ⊗ (T ⊗ X) ⟶ W) :
    A ◁ ((λ_ X).inv ≫ η_ U T ▷ X ≫ (α_ U T X).hom) ≫
        (α_ A U (T ⊗ X)).inv ≫ ((tensorRightHomEquiv A U T B).symm g) ▷ (T ⊗ X) ≫ e =
      g ▷ X ≫ (α_ B T X).hom ≫ e := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ U T ≫ g ▷ (U ⊗ T)) ▷ X ⊗≫
        (B ◁ (ε_ U T ▷ T)) ▷ X ⊗≫ e := by monoidal
    _ = g ▷ X ⊗≫ (B ◁ (T ◁ η_ U T ⊗≫ ε_ U T ▷ T)) ▷ X ⊗≫ e := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

theorem leftEquiv_app {A T : D} (g : A ⟶ T ⊗ p.obj) (X : P.FullSubcategory) :
    (leftEquiv p A T g).app X = g ▷ X.obj ≫ (α_ T p.obj X.obj).hom ≫ T ◁ p.ev.app X := by
  let t := tensorLeftAdjunction T (Tᘁ)
  have point (s : (P.ι ⋙ tensorLeft A) ⋙ tensorLeft (Tᘁ) ⟶ P.ι ⋙ tensorRight V) :
      (((t.whiskerRight C).homEquiv (P.ι ⋙ tensorLeft A) (P.ι ⋙ tensorRight V)) s).app X =
        t.homEquiv _ _ (s.app X) := by
    change ((t.whiskerRight C).unit.app _).app X ≫ (tensorLeft T).map (s.app X) = _
    rw [Adjunction.whiskerRight_unit_app_app]
    rfl
  simp only [leftEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  erw [point, show t = tensorLeftAdjunction T (Tᘁ) from rfl,
    tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (tensorLeftHomEquiv _ T (Tᘁ) _).eq_symm_apply.mp (tensor_mate g (p.ev.app X))

theorem rightEquiv_app {A : D} {T : P.FullSubcategory} {h : P (ᘁT.obj)}
    (g : A ⟶ p.obj ⊗ T.obj) (X : P.FullSubcategory) :
    (rightEquiv p A T h g).app X =
      g ▷ X.obj ≫ (α_ p.obj T.obj X.obj).hom ≫ p.ev.app (T ⊗ X) ≫ (α_ T.obj X.obj V).hom := by
  simp only [rightEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id, Category.id_comp, NatTrans.comp_app, Adjunction.homEquiv, Equiv.coe_fn_mk,
    Adjunction.whiskerLeft_unit_app_app]
  let f := (tensorRightHomEquiv A (ᘁT.obj) T.obj p.obj).symm g
  change (A ◁ (tensorLeftAdjunction (ᘁT.obj) T.obj).unit.app X.obj ≫
    (α_ A (ᘁT.obj) (T.obj ⊗ X.obj)).inv ≫ f ▷ (T.obj ⊗ X.obj) ≫ p.ev.app (T ⊗ X)) ≫ _ = _
  have hu : (tensorLeftAdjunction (ᘁT.obj) T.obj).unit.app X.obj =
      (λ_ X.obj).inv ≫ η_ (ᘁT.obj) T.obj ▷ X.obj ≫ (α_ (ᘁT.obj) T.obj X.obj).hom := by
    dsimp [tensorLeftAdjunction, Adjunction.mkOfHomEquiv, tensorLeftHomEquiv]
    simp
  rw [hu]
  erw [shift_mate g (p.ev.app (T ⊗ X))]
  simp only [Category.assoc]
  rfl

end CatLib.RelativeEnd
