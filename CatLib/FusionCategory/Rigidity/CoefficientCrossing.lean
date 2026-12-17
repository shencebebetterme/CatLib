/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:19:22 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.AveragingShift

/-! # Moving coefficients across the final cochain variable

For `Q ∈ Z(F)` and `A = F(I(𝟙))`, the crossing of `Q` converts evaluation
of a family with output parameter `R ⊗ Q` into a map with output
`(R ⊗ FX) ⊗ Q`. Thus one copy of `A` in the cobar resolution corresponds
to one extra natural variable. The relative hexagon supplies the comparison
with merging two adjacent variables via `μ F X Y`.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

section Crossing
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (Q : RelativeCenter F) (R : D)

/-- Move `Q` past `FX` while retaining the prefix `R`. -/
def cross (X : C) : (R ⊗ Q.1) ⊗ F.obj X ⟶ (R ⊗ F.obj X) ⊗ Q.1 :=
  (α_ R Q.1 (F.obj X)).hom ≫ R ◁ (Q.2.β X).hom ≫ (α_ R (F.obj X) Q.1).inv

/-- Naturality in the test object `X` of the relative center. -/
@[reassoc] theorem cross_natural {X Y : C} (f : X ⟶ Y) :
    (R ⊗ Q.1) ◁ F.map f ≫ cross F Q R Y =
      cross F Q R X ≫ (R ◁ F.map f) ▷ Q.1 := by
  unfold cross
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, Q.2.naturality]
  monoidal

/-- The crossings assemble into a natural isomorphism
`(R ⊗ Q) ⊗ F(−) ≅ (R ⊗ F(−)) ⊗ Q`. -/
def crossIso : F ⋙ tensorLeft (R ⊗ Q.1) ≅ F ⋙ tensorLeft R ⋙ tensorRight Q.1 :=
  NatIso.ofComponents (fun X => α_ _ _ _ ≪≫ whiskerLeftIso R (Q.2.β X) ≪≫ (α_ _ _ _).symm)
    (fun f => cross_natural F Q R f)

@[simp] theorem crossIso_hom_app (X : C) :
    (crossIso F Q R).hom.app X = cross F Q R X := rfl

/-- Crossing `Q` successively past `FX` and `FY` equals crossing once
past `F(X ⊗ Y)` after changing the parenthesization and tensorators. -/
@[reassoc] theorem cross_merge (X Y : C) :
    cross F Q R X ▷ F.obj Y ≫ cross F Q (R ⊗ F.obj X) Y =
      (α_ _ _ _).hom ≫ (R ⊗ Q.1) ◁ μ F X Y ≫ cross F Q R (X ⊗ Y) ≫
        (R ◁ δ F X Y ≫ (α_ _ _ _).inv) ▷ Q.1 := by
  have h := Q.2.monoidal X Y
  simp only [μIso_hom] at h
  have w : Q.1 ◁ μ F X Y ≫ (Q.2.β (X ⊗ Y)).hom ≫ δ F X Y ▷ Q.1 =
      (α_ _ _ _).inv ≫ (Q.2.β X).hom ▷ F.obj Y ≫ (α_ _ _ _).hom ≫
        F.obj X ◁ (Q.2.β Y).hom ≫ (α_ _ _ _).inv := by
    rw [← Category.assoc, h]
    simp only [Category.assoc, ← comp_whiskerRight, μ_δ, id_whiskerRight, Category.comp_id]
  unfold cross
  calc
    _ = 𝟙 _ ⊗≫ R ◁ (Q.1 ◁ μ F X Y ≫ (Q.2.β (X ⊗ Y)).hom ≫ δ F X Y ▷ Q.1) ⊗≫ 𝟙 _ := by
      rw [w]
      monoidal
    _ = _ := by monoidal

/-- Changing the prefix by `b : R ⟶ R'` commutes with the crossing. -/
@[reassoc] theorem cross_naturality {R R' : D} (b : R ⟶ R') (X : C) :
    (b ▷ Q.1) ▷ F.obj X ≫ cross F Q R' X =
      cross F Q R X ≫ (b ▷ F.obj X) ▷ Q.1 := by
  unfold cross
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

/-- Extending the prefix by `W` amounts to left whiskering. -/
@[reassoc] theorem cross_prefix (W R : D) (X : C) :
    (α_ W R Q.1).inv ▷ F.obj X ≫ cross F Q (W ⊗ R) X =
      (α_ W (R ⊗ Q.1) (F.obj X)).hom ≫ W ◁ cross F Q R X ≫
        (α_ W (R ⊗ F.obj X) Q.1).inv ≫ (α_ W R (F.obj X)).inv ▷ Q.1 := by
  unfold cross
  monoidal

private theorem evaluation_cross {Q A T : D} (R : D)
    (b : Q ⊗ T ≅ T ⊗ Q) (c : A ⊗ T ≅ T ⊗ A) (p : A ⟶ 𝟙_ D) :
    ((α_ R (Q ⊗ A) T).hom ≫ R ◁ (RelativeHalfBraiding.crossProduct b c).hom ≫
      (α_ R T (Q ⊗ A)).inv) ≫ (R ⊗ T) ◁ (Q ◁ p ≫ (ρ_ Q).hom) =
    (α_ R Q A).inv ▷ T ≫ (α_ (R ⊗ Q) A T).hom ≫
      (R ⊗ Q) ◁ (c.hom ≫ T ◁ p ≫ (ρ_ T).hom) ≫
        (α_ R Q T).hom ≫ R ◁ b.hom ≫ (α_ R T Q).inv := by
  simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ R ◁ Q ◁ c.hom ⊗≫ R ◁ (b.hom ▷ A ≫ (T ⊗ Q) ◁ p) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Crossing

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

local notation "A" => cochainEnd k F

/-- Cross the last cobar term `Q ⊗ A` past `FX`, then remove `A` by
the projection `A ⟶ 𝟙`. -/
def peel (Q : RelativeCenter F) (R : D) (X : C) :
    (R ⊗ ((step k F).obj Q).1) ⊗ F.obj X ⟶ (R ⊗ F.obj X) ⊗ Q.1 :=
  cross F ((step k F).obj Q) R X ≫ (R ⊗ F.obj X) ◁ (Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom)

/-- Adjacent variables can be merged before removing the last cobar factor. -/
@[reassoc] theorem peel_merge (Q : RelativeCenter F) (R : D) (X Y : C) :
    cross F ((step k F).obj Q) R X ▷ F.obj Y ≫ peel k F Q (R ⊗ F.obj X) Y =
      (α_ _ _ _).hom ≫ (R ⊗ ((step k F).obj Q).1) ◁ μ F X Y ≫ peel k F Q R (X ⊗ Y) ≫
        (R ◁ δ F X Y ≫ (α_ _ _ _).inv) ▷ Q.1 := by
  unfold peel
  rw [cross_merge_assoc, Category.assoc, whisker_exchange]

/-- Peeling is natural in the prefix `R`. -/
@[reassoc] theorem peel_naturality (Q : RelativeCenter F) {R R' : D} (b : R ⟶ R') (X : C) :
    (b ▷ ((step k F).obj Q).1) ▷ F.obj X ≫ peel k F Q R' X =
      peel k F Q R X ≫ (b ▷ F.obj X) ▷ Q.1 := by
  unfold peel
  rw [cross_naturality_assoc, Category.assoc, whisker_exchange]

/-- A fixed extra prefix `W` passes through peeling via the associators. -/
@[reassoc] theorem peel_prefix (Q : RelativeCenter F) (W R : D) (X : C) :
    (α_ W R ((step k F).obj Q).1).inv ▷ F.obj X ≫ peel k F Q (W ⊗ R) X =
      (α_ W (R ⊗ ((step k F).obj Q).1) (F.obj X)).hom ≫ W ◁ peel k F Q R X ≫
        (α_ W (R ⊗ F.obj X) Q.1).inv ≫ (α_ W R (F.obj X)).inv ▷ Q.1 := by
  unfold peel
  rw [cross_prefix_assoc, whiskerLeft_comp W, Category.assoc]
  erw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

/-- Peeling `Q ⊗ A` is ordinary end evaluation followed by the crossing of `Q`. -/
theorem peel_eq_evaluate (Q : RelativeCenter F) (R : D) (X : C) :
    peel k F Q R X =
      (α_ R Q.1 A).inv ▷ F.obj X ≫ (α_ (R ⊗ Q.1) A (F.obj X)).hom ≫
        (R ⊗ Q.1) ◁ evaluate k F X ≫ cross F Q R X := by
  exact evaluation_cross R (Q.2.β X) ((coinducedUnit k F).2.β X) (projection k F)

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)]
attribute [local instance] hasRightDualTensor

/-- A morphism `P ⟶ R ⊗ (Q ⊗ A)` represents a natural family
`P ⊗ FX ⟶ (R ⊗ FX) ⊗ Q`. -/
def peelEquiv (P R : D) (Q : RelativeCenter F) [HasRightDual R] [HasRightDual Q.1] :
    (P ⟶ R ⊗ ((step k F).obj Q).1) ≃ (F ⋙ tensorLeft P ⟶ F ⋙ tensorLeft R ⋙ tensorRight Q.1) :=
  ((Iso.refl P).homCongr (α_ R Q.1 A).symm).trans <|
    (coefficientEquiv k F P (R ⊗ Q.1)).trans ((Iso.refl _).homCongr (crossIso F Q R))

/-- Evaluation on `X` first tensors the representing map by `FX`, then peels. -/
theorem peelEquiv_app {P R : D} {Q : RelativeCenter F} [HasRightDual R] [HasRightDual Q.1]
    (f : P ⟶ R ⊗ ((step k F).obj Q).1) (X : C) :
    (peelEquiv k F P R Q f).app X = f ▷ F.obj X ≫ peel k F Q R X := by
  simp only [peelEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, NatTrans.comp_app, coefficientEquiv_app,
    crossIso_hom_app, evaluateAt, Category.assoc, peel_eq_evaluate]
  change (𝟙 P ≫ f ≫ (α_ R Q.1 A).inv) ▷ F.obj X ≫ _ = _
  rw [Category.id_comp, comp_whiskerRight, Category.assoc]

/-- The family of peeled maps detects equality of representing arrows. -/
theorem peel_ext {P R : D} {Q : RelativeCenter F} [HasRightDual R] [HasRightDual Q.1]
    {f g : P ⟶ R ⊗ ((step k F).obj Q).1}
    (h : ∀ X, f ▷ F.obj X ≫ peel k F Q R X = g ▷ F.obj X ≫ peel k F Q R X) :
    f = g := by
  apply (peelEquiv k F P R Q).injective
  ext X
  rw [peelEquiv_app, peelEquiv_app, h]

end CatLib.DavydovYetter
