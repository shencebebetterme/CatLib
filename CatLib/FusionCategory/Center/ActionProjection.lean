/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:23:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionProjection
public import CatLib.TensorCategory.Module.DualCenterAction
public import CatLib.TensorCategory.Module.ActionDualAdjunction

/-! # Projecting the central induction of an arbitrary object

The summand at i of the central induction of P is (i ⊗ P) ⊗ iᘁ.
By taking mates one can read a map into this term as a family of maps
from iᘁ-translates to P acting on iᘁ-translates.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.ActionProjection
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Mate
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (Z : Center C) {P : C} (a : Z.1 ⟶ P) (X Y : C) [ExactPairing X Y]

private theorem cross_cup :
    (ρ_ Z.1).inv ≫ Z.1 ◁ η_ X Y ≫ (α_ Z.1 X Y).inv ≫ (Z.2.β X).hom ▷ Y =
      (λ_ Z.1).inv ≫ η_ X Y ▷ Z.1 ≫ (α_ X Y Z.1).hom ≫
        X ◁ (Z.2.β Y).inv ≫ (α_ X Z.1 Y).inv := by
  have eq := Z.2.naturality (η_ X Y)
  rw [Z.2.monoidal, halfBraiding_unit Z] at eq
  calc
    _ = (ρ_ Z.1).inv ≫ (Z.1 ◁ η_ X Y ≫ (α_ _ _ _).inv ≫
        (Z.2.β X).hom ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ (Z.2.β Y).hom ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).hom ≫ X ◁ (Z.2.β Y).inv ≫ (α_ _ _ _).inv := by
      simp [Category.assoc, ← whiskerLeft_comp_assoc]
    _ = _ := by rw [eq]; simp

theorem cross_mate :
    tensorRightHomEquiv Z.1 X Y (X ⊗ P) ((Z.2.β X).hom ≫ X ◁ a) ≫ (α_ X P Y).hom =
    tensorLeftHomEquiv Z.1 X Y (P ⊗ Y) ((Z.2.β Y).inv ≫ a ▷ Y) := by
  dsimp [tensorRightHomEquiv, tensorLeftHomEquiv]
  rw [comp_whiskerRight]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  rw [show (((ρ_ Z.1).inv ≫ _) ≫ _) ≫ _ = _ by
    simpa only [Category.assoc] using cross_cup Z X Y]
  monoidal

end Mate


section Action
variable {C : Type*} [Category* C] [MonoidalCategory C] (Z : Center C)
    {P : C} (a : Z.1 ⟶ P) {M : Type*} [Category* M] [MonoidalLeftAction C M]

/-- Act on the object with the chosen map to P. -/
def counit (m : M) : Z.1 ⊙ₗ m ⟶ P ⊙ₗ m := a ⊵ₗ m

/-- Compare a component at a translate with the translate of the original component. -/
def test (X : C) (n : M) : X ⊙ₗ Z.1 ⊙ₗ n ⟶ P ⊙ₗ X ⊙ₗ n :=
  (centralActionIso Z X n).inv ≫ counit Z a (X ⊙ₗ n)

private theorem test_eq (X : C) (n : M) :
    test Z a X n = (αₗ X Z.1 n).inv ≫
      ((Z.2.β X).inv ≫ a ▷ X) ⊵ₗ n ≫ (αₗ P X n).hom := by
  simp [test, centralActionIso, counit, -actionHomLeft_action, whiskerRight_actionHomLeft]

private theorem mate_action (X Y : C) [ExactPairing X Y] (n : M) :
    (actionDualAdjunction M X Y).homEquiv (Z.1 ⊙ₗ n) (P ⊙ₗ Y ⊙ₗ n) (test Z a Y n) =
      (tensorLeftHomEquiv Z.1 X Y (P ⊗ Y) ((Z.2.β Y).inv ≫ a ▷ Y)) ⊵ₗ n ≫
        (αₗ X (P ⊗ Y) n).hom ≫ X ⊴ₗ (αₗ P Y n).hom := by
  let f := (Z.2.β Y).inv ≫ a ▷ Y
  rw [test_eq]
  change ((λₗ[C] (Z.1 ⊙ₗ n)).inv ≫ η_ X Y ⊵ₗ (Z.1 ⊙ₗ n) ≫
    (αₗ X Y (Z.1 ⊙ₗ n)).hom) ≫ X ⊴ₗ ((αₗ Y Z.1 n).inv ≫ f ⊵ₗ n ≫ (αₗ P Y n).hom) =
    ((λ_ Z.1).inv ≫ η_ X Y ▷ Z.1 ≫ (α_ X Y Z.1).hom ≫ X ◁ f) ⊵ₗ n ≫ (αₗ X (P ⊗ Y) n).hom ≫ X ⊴ₗ (αₗ P Y n).hom
  simp [-actionHomLeft_action, actionAssociator_hom, -inv_actionHomLeft,
    actionIso_inv, whiskerRight_actionHomLeft, Category.assoc]

open Functor.LaxLeftLinear

@[reassoc] theorem counit_naturality {m n : M} (f : m ⟶ n) :
    Z.1 ⊴ₗ f ≫ counit Z a n = counit Z a m ≫ P ⊴ₗ f := by
  simp [counit, action_exchange]

@[reassoc] theorem test_left {X Y : C} (f : X ⟶ Y) (n : M) :
    f ⊵ₗ (Z.1 ⊙ₗ n) ≫ test Z a Y n = test Z a X n ≫ P ⊴ₗ (f ⊵ₗ n) := by
  let F := (ModuleFunctor.centralTranslation (M := M) Z).toFunctor
  change f ⊵ₗ F.obj n ≫ μₗ F Y n ≫ counit Z a _ = (μₗ F X n ≫ counit Z a _) ≫ _
  rw [μₗ_naturality_left_assoc, Category.assoc]
  erw [counit_naturality Z a]

@[reassoc] theorem test_right (X : C) {m n : M} (f : m ⟶ n) :
    X ⊴ₗ (Z.1 ⊴ₗ f) ≫ test Z a X n = test Z a X m ≫ P ⊴ₗ X ⊴ₗ f := by
  let F := (ModuleFunctor.centralTranslation (M := M) Z).toFunctor
  change X ⊴ₗ F.map f ≫ μₗ F X n ≫ counit Z a _ = (μₗ F X m ≫ counit Z a _) ≫ _
  rw [μₗ_naturality_right_assoc, Category.assoc]
  erw [counit_naturality Z a]

theorem test_unit (n : M) :
    test Z a (𝟙_ C) n ≫ P ⊴ₗ (λₗ[C] n).hom = (λₗ[C] (Z.1 ⊙ₗ n)).hom ≫ counit Z a n := by
  let F := (ModuleFunctor.centralTranslation (M := M) Z).toFunctor
  change (μₗ F (𝟙_ C) n ≫ counit Z a _) ≫ _ = (λₗ[C] (F.obj n)).hom ≫ _
  rw [μₗ_unitality F, Category.assoc, Category.assoc]
  erw [counit_naturality Z a]

theorem test_tensor (X Y : C) (n : M) :
    (αₗ X Y (Z.1 ⊙ₗ n)).hom ≫ X ⊴ₗ (centralActionIso Z Y n).inv ≫ test Z a X (Y ⊙ₗ n) =
      test Z a (X ⊗ Y) n ≫ P ⊴ₗ (αₗ X Y n).hom := by
  let F := (ModuleFunctor.centralTranslation (M := M) Z).toFunctor
  change (αₗ X Y (F.obj n)).hom ≫ X ⊴ₗ μₗ F Y n ≫ μₗ F X _ ≫ counit Z a _ =
    (μₗ F (X ⊗ Y) n ≫ counit Z a _) ≫ _
  rw [← μₗ_associativity_assoc, Category.assoc]
  erw [counit_naturality Z a]

end Action

attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (P : C)

local notation "U" => centralInductionObj (C := C) k P
local notation "E" => endCounit (C := C) k P
local notation "W" => (fun j : SimpleClass C => (SimpleClass.rep j ⊗ P) ⊗ (SimpleClass.rep j)ᘁ)

private theorem projected_mate (i : SimpleClass C) :
    biproduct.π W i ≫ (α_ i.rep P (i.repᘁ : C)).hom =
      tensorLeftHomEquiv (U).1 i.rep (i.repᘁ) (P ⊗ (i.repᘁ : C))
        (((U).2.β (i.repᘁ)).inv ≫ E ▷ (i.repᘁ : C)) := by
  have hb := crossing_endCounit k (U).2 (endCrossing_evaluation k P) i.rep
  have app := inductionEndEquiv_app_rep k (𝟙 (inductionEnd P)) i
  rw [Category.id_comp] at app
  have h := cross_mate (U) E i.rep (i.repᘁ)
  erw [hb, endEvaluation, app, Equiv.apply_symm_apply] at h
  exact h


/-- Maps into the action of `I(P)` are arbitrary maps on simple translates,
with the simple representatives indexed in dual order. -/
def components (m n : M) :
    (m ⟶ (U).1 ⊙ₗ n) ≃ (∀ i : SimpleClass C, (i.repᘁ : C) ⊙ₗ m ⟶ P ⊙ₗ (i.repᘁ : C) ⊙ₗ n) := by
  let F := actionRight C n
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let e : (m ⟶ (U).1 ⊙ₗ n) ≃ (∀ i, m ⟶ F.obj (W i)) := {
    toFun f i := f ≫ F.map (biproduct.π W i)
    invFun f := ∑ i, f i ≫ F.map (biproduct.ι W i)
    left_inv f := by
      dsimp only
      simp only [Category.assoc, ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum]
      erw [biproduct.total (f := W), F.map_id, Category.comp_id]
    right_inv f := by
      funext i
      dsimp only
      erw [Preadditive.sum_comp, Finset.sum_eq_single i]
      · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
      · intro j _ h
        rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ h, F.map_zero, comp_zero]
      · simp }
  exact e.trans (Equiv.piCongrRight fun i =>
    ((Iso.refl m).homCongr (F.mapIso (α_ i.rep P (i.repᘁ : C)) ≪≫
      αₗ i.rep (P ⊗ (i.repᘁ : C)) n ≪≫ (actionLeft M i.rep).mapIso (αₗ P (i.repᘁ) n))).trans
        ((actionDualAdjunction M i.rep (i.repᘁ)).homEquiv _ _).symm)

/-- In module-functor language each projected component is an inverse
crossing followed by evaluation at P. -/
theorem components_apply {m n : M} (f : m ⟶ (U).1 ⊙ₗ n) (i : SimpleClass C) :
    components k P m n f i = (i.repᘁ : C) ⊴ₗ f ≫ test (U) E (i.repᘁ) n := by
  let F := actionRight C n
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let A := actionDualAdjunction M i.rep (i.repᘁ)
  apply (A.homEquiv _ _).injective
  rw [show (i.repᘁ : C) ⊴ₗ f = (actionLeft M (i.repᘁ : C)).map f by rfl]
  rw [A.homEquiv_naturality_left, mate_action]
  change A.homEquiv m (P ⊙ₗ i.repᘁ ⊙ₗ n) ((A.homEquiv m (P ⊙ₗ i.repᘁ ⊙ₗ n)).symm
    ((Iso.refl m).homCongr (F.mapIso (α_ i.rep P (i.repᘁ : C)) ≪≫
      αₗ i.rep (P ⊗ (i.repᘁ : C)) n ≪≫ (actionLeft M i.rep).mapIso (αₗ P (i.repᘁ) n)) (f ≫ F.map (biproduct.π W i)))) = _
  rw [Equiv.apply_symm_apply, ← projected_mate]
  simp [Iso.homCongr, F, Category.assoc]

end CatLib.FusionCenter.ActionProjection
