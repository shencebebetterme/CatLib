/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:11:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.MonodromyEndEvaluation
public import CatLib.FusionCategory.Indicators.HigherTraceContraction

/-! # Pairing an induction coefficient with an external central loop -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Creating a central dual pair commutes with moving the spectator strand across it. -/
theorem coevaluation_halfBraiding (W : Center C) (X : C) :
    let D := (Wᘁ : Center C)
    let cup := η_ W.1 (W.1ᘁ : C)
    𝟙 X ⊗≫ X ◁ cup ⊗≫ (W.2.β X).inv ▷ D.1 ⊗≫ 𝟙 (W.1 ⊗ (X ⊗ D.1)) =
      𝟙 X ⊗≫ cup ▷ X ⊗≫ W.1 ◁ (D.2.β X).hom ⊗≫ 𝟙 (W.1 ⊗ (X ⊗ D.1)) := by
  intro D cup
  have h := (η_ W (Wᘁ : Center C)).comm X
  change cup ▷ X ≫ ((α_ W.1 D.1 X).hom ≫ W.1 ◁ (D.2.β X).hom ≫ (α_ W.1 X D.1).inv ≫
    (W.2.β X).hom ▷ D.1 ≫ (α_ X W.1 D.1).hom) =
      ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ cup at h
  calc
    _ = 𝟙 X ⊗≫ (((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ cup) ⊗≫ (W.2.β X).inv ▷ D.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 X ⊗≫ cup ▷ X ⊗≫ W.1 ◁ (D.2.β X).hom ⊗≫
        ((W.2.β X).hom ≫ (W.2.β X).inv) ▷ D.1 ⊗≫ 𝟙 _ := by rw [←h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The central strand accompanies the test through the spherical trace. -/
def centralTest (W : Center C) {A V X : C} (K : X ⊗ V ⟶ A ⊗ X) :
    (W.1 ⊗ X) ⊗ V ⟶ A ⊗ (W.1 ⊗ X) :=
  𝟙 _ ⊗≫ W.1 ◁ K ⊗≫ (W.2.β A).hom ▷ X ⊗≫ 𝟙 _

/-- Closing the left coefficient with the external loop is equivalently the
ordinary trace of the right coefficient against the test on `W ⊗ X`. -/
theorem trace_monodromy_coefficient (p : PivotalStructure C) (W : Center C) {A V X : C}
    (F : A ⊗ (W.1 ⊗ X) ⟶ (W.1 ⊗ X) ⊗ V) (K : X ⊗ V ⟶ A ⊗ X) :
    let D := (Wᘁ : Center C)
    let L : A ⊗ X ⟶ X ⊗ V :=
      𝟙 (A ⊗ X) ⊗≫ (A ◁ η_ W.1 (W.1ᘁ : C)) ▷ X ⊗≫ A ◁ (W.1 ◁ (D.2.β X).hom) ⊗≫
      F ▷ D.1 ⊗≫ (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ pivotalCap p W.1 ⊗≫ 𝟙 (X ⊗ V)
    pivotalEndTrace p (L ≫ K) = pivotalEndTrace p (F ≫ centralTest W K) := by
  intro D L
  let cup := η_ W.1 (W.1ᘁ : C)
  let cap := pivotalCap p W.1
  let S : (A ⊗ X) ⊗ W.1 ⟶ A ⊗ (W.1 ⊗ X) := (α_ A X W.1).hom ≫ A ◁ (W.2.β X).inv
  let H : (W.1 ⊗ X) ⊗ V ⟶ (A ⊗ X) ⊗ W.1 :=
    (α_ W.1 X V).hom ≫ (W.2.β (X ⊗ V)).hom ≫ K ▷ W.1
  have swap : H ≫ S = centralTest W K := by
    dsimp only [H,S]
    rw [Category.assoc,←W.2.naturality K,W.2.monoidal]
    calc
      _ = 𝟙 _ ⊗≫ W.1 ◁ K ⊗≫ (W.2.β A).hom ▷ X ⊗≫
        A ◁ ((W.2.β X).hom ≫ (W.2.β X).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; dsimp only [centralTest]; monoidal
  have half : pivotalPartialRight p (S ≫ F ≫ H) = L ≫ K := by
    let c (h : X ⟶ W.1 ⊗ (X ⊗ D.1)) : A ⊗ X ⟶ A ⊗ X :=
      𝟙 _ ⊗≫ A ◁ h ⊗≫ F ▷ D.1 ⊗≫ (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫
      ((X ⊗ V) ◁ cap ≫ K ▷ (𝟙_ C)) ⊗≫ 𝟙 _
    calc
      _ = c (𝟙 X ⊗≫ X ◁ cup ⊗≫ (W.2.β X).inv ▷ D.1 ⊗≫ 𝟙 _) := by
        dsimp only [pivotalPartialRight,S,H,c,cup,cap]
        rw [whisker_exchange K (pivotalCap p W.1)]
        monoidal
      _ = c (𝟙 X ⊗≫ cup ▷ X ⊗≫ W.1 ◁ (D.2.β X).hom ⊗≫ 𝟙 _) :=
        congrArg c (coevaluation_halfBraiding W X)
      _ = _ := by dsimp only [L,c,cup,cap]; monoidal
  calc
    _ = pivotalEndTrace p (S ≫ F ≫ H) := by
      rw [←half]; exact congrArg End.asHom (trace_partial_right p _).symm
    _ = pivotalEndTrace p ((F ≫ H) ≫ S) := pivotalEndTrace_cyclic p _ _
    _ = _ := by rw [Category.assoc,swap]

/-- Creating a dual pair next to a central strand allows the crossing to
be moved between the two legs of the pair. -/
theorem halfBraiding_coevaluation_slide (W : Center C) (V : C) :
    let T := (Vᘁ : C)
    let cup := η_ V T
    𝟙 W.1 ⊗≫ W.1 ◁ cup ⊗≫ (W.2.β V).hom ▷ T ⊗≫ 𝟙 (V ⊗ (W.1 ⊗ T)) =
      𝟙 W.1 ⊗≫ cup ▷ W.1 ⊗≫ V ◁ (W.2.β T).inv ⊗≫ 𝟙 (V ⊗ (W.1 ⊗ T)) := by
  intro T cup
  have h := W.2.naturality cup
  rw [halfBraiding_unit W] at h
  calc
    _ = 𝟙 W.1 ⊗≫ W.1 ◁ cup ⊗≫ (W.2.β V).hom ▷ T ⊗≫
      V ◁ ((W.2.β T).hom ≫ (W.2.β T).inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 W.1 ⊗≫ (W.1 ◁ cup ≫ (W.2.β (V ⊗ T)).hom) ⊗≫ V ◁ (W.2.β T).inv ⊗≫ 𝟙 _ := by
      rw [W.2.monoidal]; monoidal
    _ = _ := by rw [h]; monoidal

/-- The external central strand extends an ordinary word test by whiskering
its tail and crossing the first output in its head. -/
theorem centralTest_wordRotationTest (W : Center C) (V : C) {S U : C}
    (tail : S ⟶ U ⊗ (Vᘁ : C)) (head : (Vᘁ : C) ⊗ U ⟶ S) :
    let T := (Vᘁ : C)
    let tail' := W.1 ◁ tail ≫ (α_ W.1 U T).inv
    let head' : T ⊗ (W.1 ⊗ U) ⟶ W.1 ⊗ S :=
      (α_ T W.1 U).inv ≫ (W.2.β T).inv ▷ U ≫ (α_ W.1 T U).hom ≫ W.1 ◁ head
    centralTest W (wordRotationTest V tail head) = wordRotationTest V tail' head' := by
  intro T tail' head'
  let pre : (W.1 ⊗ S) ⊗ V ⟶ W.1 ⊗ U :=
    𝟙 _ ⊗≫ (W.1 ◁ tail) ▷ V ⊗≫ W.1 ◁ (U ◁ ε_ V T) ⊗≫ 𝟙 _
  let cup := η_ V T
  let close (x : W.1 ⟶ V ⊗ (W.1 ⊗ T)) : (W.1 ⊗ S) ⊗ V ⟶ V ⊗ (W.1 ⊗ S) :=
    pre ⊗≫ x ▷ U ⊗≫ V ◁ (W.1 ◁ head) ⊗≫ 𝟙 _
  calc
    _ = pre ⊗≫ (W.1 ◁ cup) ▷ U ⊗≫ ((W.1 ⊗ V) ◁ head ≫ (W.2.β V).hom ▷ S) ⊗≫ 𝟙 _ := by
      dsimp only [pre,centralTest,wordRotationTest,cup,T]; monoidal
    _ = close (𝟙 W.1 ⊗≫ W.1 ◁ cup ⊗≫ (W.2.β V).hom ▷ T ⊗≫ 𝟙 _) := by
      rw [whisker_exchange]
      dsimp only [close]; monoidal
    _ = close (𝟙 W.1 ⊗≫ cup ▷ W.1 ⊗≫ V ◁ (W.2.β T).inv ⊗≫ 𝟙 _) :=
      congrArg close (halfBraiding_coevaluation_slide W V)
    _ = _ := by dsimp only [close,pre,tail',head',wordRotationTest,cup,T]; monoidal

end CatLib.FusionCenter
