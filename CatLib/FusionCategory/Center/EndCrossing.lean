module

public import CatLib.FusionCategory.Center.EndTensor

/-! # The crossing equation of the universal end

Evaluation identifies the tensor isomorphism by its action on a second tensor factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

set_option backward.isDefEq.respectTransparency false

omit [Abelian C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [Fintype (SimpleClass C)] in
private theorem whiskerRightMate_app {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {G : E ⥤ D} (a : F ⊣ G) (H : C ⥤ D) (J : C ⥤ E)
    (s : H ⋙ F ⟶ J) (X : C) :
    (((a.whiskerRight C).homEquiv H J) s).app X = a.homEquiv _ _ (s.app X) := by
  change ((a.whiskerRight C).unit.app H).app X ≫ G.map (s.app X) = _
  rw [Adjunction.whiskerRight_unit_app_app]
  rfl

private theorem leftMate_tensor {B : Type*} [Category* B] [MonoidalCategory B] [RigidCategory B]
    {A T E X W : B} (g : A ⟶ T ⊗ E) (e : E ⊗ X ⟶ W) :
    (α_ (Tᘁ) A X).inv ≫ ((tensorLeftHomEquiv A T (Tᘁ) E).symm g) ▷ X ≫ e =
      (tensorLeftHomEquiv (A ⊗ X) T (Tᘁ) W).symm (g ▷ X ≫ (α_ T E X).hom ≫ T ◁ e) := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ ((Tᘁ : B) ◁ g) ▷ X ⊗≫
        (ε_ T (Tᘁ : B) ▷ (E ⊗ X) ≫ (𝟙_ B) ◁ e) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem rightMate_tensor {B : Type*} [Category* B] [MonoidalCategory B] [RigidCategory B]
    {A T E X W : B} (g : A ⟶ E ⊗ T) (e : E ⊗ (T ⊗ X) ⟶ W) :
    A ◁ ((λ_ X).inv ≫ η_ (ᘁT) T ▷ X ≫ (α_ (ᘁT) T X).hom) ≫
        (α_ A (ᘁT) (T ⊗ X)).inv ≫
          ((tensorRightHomEquiv A (ᘁT) T E).symm g) ▷ (T ⊗ X) ≫ e =
      g ▷ X ≫ (α_ E T X).hom ≫ e := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (ᘁT : B) T ≫ g ▷ ((ᘁT : B) ⊗ T)) ▷ X ⊗≫
        (E ◁ (ε_ (ᘁT : B) T ▷ T)) ▷ X ⊗≫ e := by monoidal
    _ = g ▷ X ⊗≫ (E ◁ (T ◁ η_ (ᘁT : B) T ⊗≫ ε_ (ᘁT : B) T ▷ T)) ▷ X ⊗≫ e := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

theorem leftEndEquiv_app {A T V : C} (g : A ⟶ T ⊗ inductionEnd V) (X : C) :
    (leftEndEquiv k A T V g).app X =
      g ▷ X ≫ (α_ T (inductionEnd V) X).hom ≫ T ◁ (endEvaluation k V).app X := by
  simp only [leftEndEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  erw [whiskerRightMate_app, tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp only [NatTrans.comp_app, tensorLeftTensor_inv_app, inductionEndEquiv_app]
  apply (tensorLeftHomEquiv _ T (Tᘁ) _).symm.injective
  erw [Equiv.symm_apply_apply]
  exact leftMate_tensor g ((endEvaluation k V).app X)

theorem rightEndEquiv_app {A T V : C} (g : A ⟶ inductionEnd V ⊗ T) (X : C) :
    (rightEndEquiv k A T V g).app X =
      g ▷ X ≫ (α_ (inductionEnd V) T X).hom ≫ (endEvaluation k V).app (T ⊗ X) ≫ (α_ T X V).hom := by
  simp only [rightEndEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id, Category.id_comp, NatTrans.comp_app, Adjunction.homEquiv, Equiv.coe_fn_mk,
    Adjunction.whiskerLeft_unit_app_app]
  change (A ◁ (tensorLeftAdjunction (ᘁT) T).unit.app X ≫ (α_ A (ᘁT) (T ⊗ X)).inv ≫
    (inductionEndEquiv k _ V ((tensorRightHomEquiv A (ᘁT) T _).symm g)).app (T ⊗ X)) ≫
      (α_ T X V).hom = _
  rw [inductionEndEquiv_app]
  have hu : (tensorLeftAdjunction (ᘁT) T).unit.app X =
      (λ_ X).inv ≫ η_ (ᘁT) T ▷ X ≫ (α_ (ᘁT) T X).hom := by
    dsimp [tensorLeftAdjunction, Adjunction.mkOfHomEquiv, tensorLeftHomEquiv]
    simp
  rw [hu]
  erw [rightMate_tensor g ((endEvaluation k V).app (T ⊗ X))]
  simp only [Category.assoc]

end CatLib.FusionCenter
