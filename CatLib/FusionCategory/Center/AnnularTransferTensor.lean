/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:46:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.AnnularTransfer

/-! # Composing annular transfers along the wrapped tensor factor -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private def closeWith {A B X E : C} (u : 𝟙_ C ⟶ X ⊗ E) (v : X ⊗ E ⟶ 𝟙_ C)
    (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  𝟙 A ⊗≫ A ◁ u ⊗≫ f ▷ E ⊗≫ B ◁ v ⊗≫ 𝟙 B

private theorem closure_tensor_pairing (p : PivotalStructure C) (X Y : C) {A B : C}
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    let q := ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)
    let a := ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C))
      (Y₁ := ((Yᘁ : C)ᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))
    pivotalRightClosure p f = closeWith q.coevaluation'
      ((p.iso.hom.app X ⊗ₘ p.iso.hom.app Y) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ a.evaluation') f := by
  intro q a
  let W := X ⊗ Y
  let E := (Yᘁ : C) ⊗ (Xᘁ : C)
  let e := rightDualTensorIso X Y
  let b := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  let g : A ⊗ W ⟶ B ⊗ W := f
  let d : W ⟶ ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C) := p.iso.hom.app X ⊗ₘ p.iso.hom.app Y
  have hc : η_ W (Wᘁ) ≫ W ◁ e.hom = q.coevaluation' := rightDualIso_coevaluation HasRightDual.exact q
  have he : b.inv ▷ E ≫ ε_ E (Eᘁ) = a.evaluation' := rightDualIso_evaluation a HasRightDual.exact
  have cap : pivotalCap p W = W ◁ e.hom ≫ d ▷ E ≫ a.evaluation' := by
    unfold pivotalCap
    rw [p.tensor]
    change (d ≫ b.inv ≫ e.homᘁ) ▷ (Wᘁ : C) ≫ _ = _
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc b.inv e.hom,
      ← whisker_exchange_assoc d e.hom, he]
  change pivotalRightClosure p g = closeWith q.coevaluation' (d ▷ E ≫ a.evaluation') g
  dsimp only [pivotalRightClosure,closeWith]
  rw [cap, ← hc]
  calc
    _ = 𝟙 A ⊗≫ A ◁ η_ W (Wᘁ) ⊗≫
        (g ▷ (Wᘁ : C) ≫ (B ⊗ W) ◁ e.hom) ⊗≫ B ◁ (d ▷ E ≫ a.evaluation') ⊗≫ 𝟙 B := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The partial pivotal trace over a tensor product closes the inner factor
first and the outer factor second. This works for morphisms between different
objects on the open strand. -/
theorem pivotalRightClosure_tensor (p : PivotalStructure C) (X Y : C) {A B : C}
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    pivotalRightClosure p f =
      pivotalRightClosure p (pivotalRightClosure p ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) := by
  rw [closure_tensor_pairing]
  let D := (Xᘁ : C)
  let E := (Yᘁ : C)
  let M := (Dᘁ : C)
  let N := (Eᘁ : C)
  let x : X ⟶ M := p.iso.hom.app X
  let y : Y ⟶ N := p.iso.hom.app Y
  let u := η_ Y E
  let v := pivotalCap p Y
  let cap := 𝟙 ((M ⊗ N) ⊗ E ⊗ D) ⊗≫ M ◁ (ε_ E N ▷ D) ⊗≫ ε_ D M
  have cv : (x ⊗ₘ y) ▷ (E ⊗ D) ≫ cap = 𝟙 ((X ⊗ Y) ⊗ E ⊗ D) ⊗≫
      (X ◁ v) ▷ D ⊗≫ pivotalCap p X := by
    calc
      _ = 𝟙 ((X ⊗ Y) ⊗ E ⊗ D) ⊗≫ (X ◁ (y ▷ E)) ▷ D ⊗≫
          (x ▷ (N ⊗ E) ≫ M ◁ ε_ E N) ▷ D ⊗≫ ε_ D M := by rw [tensorHom_def']; dsimp only [cap]; monoidal
      _ = _ := by rw [← whisker_exchange]; dsimp only [v,pivotalCap,x,y,D,E,M,N]; monoidal
  change closeWith (η_ X D ⊗≫ (X ◁ u) ▷ D ⊗≫ 𝟙 ((X ⊗ Y) ⊗ E ⊗ D)) ((x ⊗ₘ y) ▷ (E ⊗ D) ≫ cap) f = _
  rw [cv]
  dsimp only [closeWith, pivotalRightClosure,u,v,D,E]
  monoidal

theorem pivotalRightClosure_postcomp (p : PivotalStructure C) {A B Y X : C}
    (f : A ⊗ X ⟶ B ⊗ X) (g : B ⟶ Y) :
    pivotalRightClosure p (f ≫ g ▷ X) = pivotalRightClosure p f ≫ g := by
  dsimp only [pivotalRightClosure]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc g (pivotalCap p X), rightUnitor_naturality]

/-- Whiskering an open strand commutes with closing the right strand. -/
theorem pivotalRightClosure_whiskerLeft (p : PivotalStructure C) (T : C) {A B X : C}
    (f : A ⊗ X ⟶ B ⊗ X) :
    pivotalRightClosure p ((α_ T A X).hom ≫ T ◁ f ≫ (α_ T B X).inv) =
      T ◁ pivotalRightClosure p f := by
  dsimp only [pivotalRightClosure]
  monoidal

/-- A map of the closed strand can be moved through the pivotal partial
trace in either direction. -/
theorem pivotalRightClosure_dinatural (p : PivotalStructure C) {A B X Y : C}
    (t : X ⟶ Y) (h : A ⊗ Y ⟶ B ⊗ X) :
    pivotalRightClosure p (A ◁ t ≫ h) = pivotalRightClosure p (h ≫ B ◁ t) := by
  let D := (Xᘁ : C)
  let E := (Yᘁ : C)
  let tD : E ⟶ D := tᘁ
  have hc : η_ X D ≫ t ▷ D = η_ Y E ≫ Y ◁ tᘁ := (coevaluation_comp_rightAdjointMate t).symm
  have hn : p.iso.hom.app X ≫ (tᘁ)ᘁ = t ≫ p.iso.hom.app Y := (p.iso.hom.naturality t).symm
  have cap : X ◁ tᘁ ≫ pivotalCap p X = t ▷ E ≫ pivotalCap p Y := by
    let x : X ⟶ (Dᘁ : C) := p.iso.hom.app X
    let y : Y ⟶ (Eᘁ : C) := p.iso.hom.app Y
    change X ◁ tD ≫ x ▷ D ≫ ε_ D (Dᘁ : C) = t ▷ E ≫ y ▷ E ≫ ε_ E (Eᘁ : C)
    have hxy : x ≫ tDᘁ = t ≫ y := hn
    rw [whisker_exchange_assoc x tD, ← rightAdjointMate_comp_evaluation tD,
      ← comp_whiskerRight_assoc, hxy, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 A ⊗≫ A ◁ (η_ X D ≫ t ▷ D) ⊗≫ h ▷ D ⊗≫ B ◁ pivotalCap p X ⊗≫ 𝟙 B := by
      dsimp only [pivotalRightClosure,D]; monoidal
    _ = 𝟙 A ⊗≫ A ◁ η_ Y E ⊗≫ ((A ⊗ Y) ◁ tD ≫ h ▷ D) ⊗≫ B ◁ pivotalCap p X ⊗≫ 𝟙 B := by
      rw [hc]; dsimp only [tD,D,E]; monoidal
    _ = 𝟙 A ⊗≫ A ◁ η_ Y E ⊗≫ h ▷ E ⊗≫ B ◁ (X ◁ tD ≫ pivotalCap p X) ⊗≫ 𝟙 B := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [cap]; dsimp only [pivotalRightClosure,E]; monoidal

/-- Replacing the wrapped strand by an isomorphic one preserves the transfer
if the test morphisms intertwine the comparison. -/
theorem annularTransfer_iso (p : PivotalStructure C) {V X Y : C} (e : X ≅ Y)
    (K : X ⊗ V ⟶ V ⊗ X) (L : Y ⊗ V ⟶ V ⊗ Y) (test : e.hom ▷ V ≫ L = K ≫ V ◁ e.hom)
    (B : Center C) (f : B.1 ⟶ V) : annularTransfer p K B f = annularTransfer p L B f := by
  let g := (B.2.β Y).hom ≫ Y ◁ f ≫ L ≫ V ◁ e.inv
  have a : B.1 ◁ e.hom ≫ g = (B.2.β X).hom ≫ X ◁ f ≫ K := by
    dsimp only [g]
    rw [← Category.assoc (B.1 ◁ e.hom), B.2.naturality, Category.assoc,
      ← whisker_exchange_assoc e.hom f, ← Category.assoc (e.hom ▷ V), test, Category.assoc, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have b : g ≫ V ◁ e.hom = (B.2.β Y).hom ≫ Y ◁ f ≫ L := by
    simp [g,← whiskerLeft_comp]
  dsimp only [annularTransfer]
  rw [← a, ← b]
  exact pivotalRightClosure_dinatural p e.hom g

/-- The test for two consecutive annular transfers on `V`. -/
def annularTestTensor {V X Y : C} (K : X ⊗ V ⟶ V ⊗ X) (L : Y ⊗ V ⟶ V ⊗ Y) :
    (X ⊗ Y) ⊗ V ⟶ V ⊗ (X ⊗ Y) :=
  (α_ X Y V).hom ≫ X ◁ L ≫ (α_ X V Y).inv ≫ K ▷ Y ≫ (α_ V X Y).hom

/-- Wrapping a test on a tensor product gives the composite of the two
individual transfers, with arbitrary open object and test morphisms. -/
theorem annularTransfer_tensor (p : PivotalStructure C) {V X Y : C}
    (K : X ⊗ V ⟶ V ⊗ X) (L : Y ⊗ V ⟶ V ⊗ Y) (B : Center C) (f : B.1 ⟶ V) :
    annularTransfer p (annularTestTensor K L) B f =
      annularTransfer p K B (annularTransfer p L B f) := by
  dsimp only [annularTransfer]
  rw [pivotalRightClosure_tensor]
  congr 1
  let G := (B.2.β Y).hom ≫ Y ◁ f ≫ L
  have form : (α_ B.1 X Y).hom ≫ ((B.2.β (X ⊗ Y)).hom ≫ (X ⊗ Y) ◁ f ≫ annularTestTensor K L) ≫
      (α_ V X Y).inv = (B.2.β X).hom ▷ Y ≫ ((α_ X B.1 Y).hom ≫ X ◁ G ≫ (α_ X V Y).inv) ≫ K ▷ Y := by
    rw [B.2.monoidal]
    dsimp only [annularTestTensor,G,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso,whiskerRightIso]
    monoidal
  rw [form,pivotalRightClosure_precomp,pivotalRightClosure_postcomp,pivotalRightClosure_whiskerLeft]

end CatLib.FusionCenter
