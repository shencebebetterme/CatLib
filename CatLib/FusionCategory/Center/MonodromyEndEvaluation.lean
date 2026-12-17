/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:05:51 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Indicators.HigherIndicatorTrace

/-! # Evaluating an induction family after inserting a monodromy loop

The crossing with the induction end replaces evaluation at S by evaluation
at W ⊗ S. The return crossing is the specified half-braiding of W.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private theorem cap_slides (p : PivotalStructure C) (W : Center C) (X : C) :
    let D := (Wᘁ : Center C)
    let cap := pivotalCap p W.1
    (cap ▷ X) ⊗≫ 𝟙 X =
      𝟙 _ ⊗≫ W.1 ◁ (D.2.β X).hom ⊗≫ (W.2.β X).hom ▷ D.1 ⊗≫ X ◁ cap ⊗≫ 𝟙 X := by
  intro D cap
  have comm := (pivotalCap (centerPivotal p) W).comm X
  change cap ▷ X ≫ ((λ_ X).hom ≫ (ρ_ X).inv) =
    ((α_ W.1 D.1 X).hom ≫ W.1 ◁ (D.2.β X).hom ≫ (α_ W.1 X D.1).inv ≫
    (W.2.β X).hom ▷ D.1 ≫ (α_ X W.1 D.1).hom) ≫ X ◁ cap at comm
  calc
    _ = (cap ▷ X ≫ ((λ_ X).hom ≫ (ρ_ X).inv)) ⊗≫ 𝟙 X := by monoidal
    _ = _ := by rw [comm]; monoidal

/-- Evaluating a family in tensor notation. -/
abbrev endFamilyComponent {A V : C} (t : tensorLeft A ⟶ tensorRight V) (X : C) :
    A ⊗ X ⟶ X ⊗ V := t.app X

variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- A loop insertion on an arbitrary coefficient of the induction end can
be computed entirely from its original universal family. -/
theorem monodromyLoop_family (p : PivotalStructure C) (W : Center C) {A V : C}
    (f : A ⟶ inductionEnd V) (X : C) :
    let Z := centralInductionObj k V
    let D := (Wᘁ : Center C)
    (inductionEndEquiv k A V (f ≫ (monodromyLoop p Z W).f)).app X =
      𝟙 (A ⊗ X) ⊗≫ (A ◁ η_ W.1 (W.1ᘁ : C)) ▷ X ⊗≫ A ◁ (W.1 ◁ (D.2.β X).hom) ⊗≫
      (endFamilyComponent (inductionEndEquiv k A V f) (W.1 ⊗ X)) ▷ D.1 ⊗≫
      (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ pivotalCap p W.1 ⊗≫ 𝟙 (X ⊗ V) := by
  intro Z D
  let E := inductionEnd V
  let cap := pivotalCap p W.1
  let ev : E ⊗ X ⟶ X ⊗ V := endFamilyComponent (endEvaluation k V) X
  let β : E ⊗ W.1 ⟶ W.1 ⊗ E := (Z.2.β W.1).hom
  have pass : ((W.2.β E).hom ▷ X) ⊗≫ E ◁ (W.2.β X).hom ⊗≫ ev ▷ W.1 =
      𝟙 _ ⊗≫ W.1 ◁ ev ⊗≫ (W.2.β (X ⊗ V)).hom := by
    calc
      _ = 𝟙 _ ⊗≫ (W.2.β (E ⊗ X)).hom ⊗≫ ev ▷ W.1 := by rw [W.2.monoidal]; monoidal
      _ = _ := by
        have h := W.2.naturality ev
        calc
          _ = 𝟙 _ ⊗≫ ((W.2.β (E ⊗ X)).hom ≫ ev ▷ W.1) := by monoidal
          _ = _ := by rw [←h]; monoidal
  have eval : β ▷ X ⊗≫ W.1 ◁ ev = 𝟙 ((E ⊗ W.1) ⊗ X) ⊗≫ endFamilyComponent (endEvaluation k V) (W.1 ⊗ X) ⊗≫ 𝟙 (W.1 ⊗ (X ⊗ V)) := by
    have h := endCrossing_evaluation k V W.1 X
    change β ▷ X ≫ (α_ W.1 E X).hom ≫ W.1 ◁ ev =
      (α_ E W.1 X).hom ≫ (endEvaluation k V).app (W.1 ⊗ X) ≫ (α_ W.1 X V).hom at h
    calc
      _ = β ▷ X ≫ (α_ W.1 E X).hom ≫ W.1 ◁ ev := by monoidal
      _ = _ := h.trans (by monoidal)
  let inc : A ⊗ X ⟶ ((E ⊗ W.1) ⊗ D.1) ⊗ X :=
    𝟙 (A ⊗ X) ⊗≫ ((A ◁ η_ W.1 (W.1ᘁ : C) ≫ f ▷ (W.1 ⊗ (W.1ᘁ : C))) ▷ X) ⊗≫ 𝟙 _
  calc
    _ = inc ⊗≫ ((β ≫ (W.2.β E).hom) ▷ D.1) ▷ X ⊗≫ E ◁ (cap ▷ X ⊗≫ 𝟙 X) ⊗≫ ev := by
      rw [inductionEndEquiv_app,monodromyLoop_underlying]
      dsimp only [inc]
      rw [whisker_exchange f (η_ W.1 (W.1ᘁ : C))]
      dsimp only [pivotalPartialRight,β,cap,E,ev,endFamilyComponent,D,Z]
      monoidal
    _ = inc ⊗≫ (((β ≫ (W.2.β E).hom) ▷ (D.1 ⊗ X)) ≫ ((E ⊗ W.1) ◁ (D.2.β X).hom)) ⊗≫
       (E ◁ (W.2.β X).hom) ▷ D.1 ⊗≫ ((E ⊗ X) ◁ cap ≫ ev ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [show cap ▷ X ⊗≫ 𝟙 X = _ from cap_slides p W X]
      monoidal
    _ = inc ⊗≫ (E ⊗ W.1) ◁ (D.2.β X).hom ⊗≫ (β ▷ X) ▷ D.1 ⊗≫
      (((W.2.β E).hom ▷ X) ⊗≫ E ◁ (W.2.β X).hom ⊗≫ ev ▷ W.1) ▷ D.1 ⊗≫
      (X ⊗ V) ◁ cap ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (β ≫ (W.2.β E).hom) (D.2.β X).hom,whisker_exchange ev cap]
      monoidal
    _ = inc ⊗≫ (E ⊗ W.1) ◁ (D.2.β X).hom ⊗≫ (β ▷ X ⊗≫ W.1 ◁ ev) ▷ D.1 ⊗≫
      (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ cap ⊗≫ 𝟙 _ := by rw [pass]; monoidal
    _ = _ := by
      rw [eval]
      dsimp only [endFamilyComponent]
      rw [inductionEndEquiv_app]
      dsimp only [inc,E,ev,cap,endFamilyComponent]
      let g := (D.2.β X).hom
      calc
        _ = 𝟙 (A ⊗ X) ⊗≫ (A ◁ η_ W.1 (W.1ᘁ : C)) ▷ X ⊗≫
          (f ▷ (W.1 ⊗ (D.1 ⊗ X)) ≫ (inductionEnd V) ◁ (W.1 ◁ g)) ⊗≫
          endFamilyComponent (endEvaluation k V) (W.1 ⊗ X) ▷ D.1 ⊗≫
          (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ pivotalCap p W.1 ⊗≫ 𝟙 (X ⊗ V) := by
            dsimp only [g,endFamilyComponent]; monoidal
        _ = _ := by rw [← whisker_exchange f (W.1 ◁ g)]; dsimp only [g,endFamilyComponent]; monoidal

/-- For the cut of the induced twist, the inserted loop evaluates the original
unit projection on the object `W ⊗ X`. -/
theorem monodromyLoop_unitFamily (p : PivotalStructure C) (W : Center C) (V X : C) :
    let Z := centralInductionObj k V
    let D := (Wᘁ : Center C)
    endFamilyComponent (inductionEndEquiv k V V
      (endCounitSection k V ≫ (monodromyLoop p Z W).f)) X =
      𝟙 (V ⊗ X) ⊗≫ (V ◁ η_ W.1 (W.1ᘁ : C)) ▷ X ⊗≫ V ◁ (W.1 ◁ (D.2.β X).hom) ⊗≫
      (endFamilyComponent (unitFamily k V) (W.1 ⊗ X)) ▷ D.1 ⊗≫
      (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ pivotalCap p W.1 ⊗≫ 𝟙 (X ⊗ V) := by
  simpa only [endFamilyComponent,endCounitSection,Equiv.apply_symm_apply] using
    monodromyLoop_family k p W (endCounitSection k V) X

end CatLib.FusionCenter
