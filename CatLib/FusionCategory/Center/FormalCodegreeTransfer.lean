/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.FusionCategory.Center.Induction

/-! # The fusion action on functionals of a central object

Wrapping a simple object around a central object gives an operator on
underlying functionals. Closing two successive strands is the operator of
their tensor product. For the induced unit these operators give central
endomorphisms by adjunction.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Cap on a right-closed strand supplied by the pivot. -/
def pivotalCap (p : PivotalStructure C) (X : C) : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  p.iso.hom.app X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)

/-- Close the X leg of a map Z ⊗ X → X with a given cup and cap. -/
def closeStrand {Z X E : C} (u : 𝟙_ C ⟶ X ⊗ E) (v : X ⊗ E ⟶ 𝟙_ C)
    (g : Z ⊗ X ⟶ X) : Z ⟶ 𝟙_ C :=
  𝟙 Z ⊗≫ Z ◁ u ⊗≫ g ▷ E ⊗≫ v

/-- Action of an object on a functional on the underlying central object. -/
def transfer (p : PivotalStructure C) (X : C) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : Z.1 ⟶ 𝟙_ C :=
  closeStrand (η_ X (Xᘁ)) (pivotalCap p X) ((Z.2.β X).hom ≫ X ◁ f ≫ (ρ_ X).hom)

private theorem transfer_tensor_pairing (p : PivotalStructure C) (X Y : C) (Z : Center C)
    (f : Z.1 ⟶ 𝟙_ C) :
    let W := X ⊗ Y
    let q := ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)
    let a := ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C))
      (Y₁ := ((Yᘁ : C)ᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))
    transfer p W Z f = closeStrand q.coevaluation'
      ((p.iso.hom.app X ⊗ₘ p.iso.hom.app Y) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ a.evaluation')
      ((Z.2.β W).hom ≫ W ◁ f ≫ (ρ_ W).hom) := by
  intro W q a
  let E := (Yᘁ : C) ⊗ (Xᘁ : C)
  let e := rightDualTensorIso X Y
  let b := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  let g : Z.1 ⊗ W ⟶ W := (Z.2.β W).hom ≫ W ◁ f ≫ (ρ_ W).hom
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
  change closeStrand (η_ W (Wᘁ)) (pivotalCap p W) g = closeStrand q.coevaluation' (d ▷ E ≫ a.evaluation') g
  rw [cap, ← hc]
  dsimp only [closeStrand]
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ W (Wᘁ) ⊗≫ (g ▷ (Wᘁ : C) ≫ W ◁ e.hom) ⊗≫ d ▷ E ⊗≫ a.evaluation' := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Transfer operators multiply according to tensor product. -/
theorem transfer_tensor (p : PivotalStructure C) (X Y : C) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    transfer p (X ⊗ Y) Z f = transfer p X Z (transfer p Y Z f) := by
  rw [transfer_tensor_pairing]
  let B := (Xᘁ : C)
  let E := (Yᘁ : C)
  let M := (Bᘁ : C)
  let N := (Eᘁ : C)
  let x : X ⟶ M := p.iso.hom.app X
  let y : Y ⟶ N := p.iso.hom.app Y
  let g : Z.1 ⊗ Y ⟶ Y := (Z.2.β Y).hom ≫ Y ◁ f ≫ (ρ_ Y).hom
  let u := η_ Y E
  let v := pivotalCap p Y
  let cap := 𝟙 ((M ⊗ N) ⊗ E ⊗ B) ⊗≫ M ◁ (ε_ E N ▷ B) ⊗≫ ε_ B M
  have cv : (x ⊗ₘ y) ▷ (E ⊗ B) ≫ cap = 𝟙 ((X ⊗ Y) ⊗ E ⊗ B) ⊗≫
      (X ◁ v) ▷ B ⊗≫ pivotalCap p X := by
    calc
      _ = 𝟙 ((X ⊗ Y) ⊗ E ⊗ B) ⊗≫ (X ◁ (y ▷ E)) ▷ B ⊗≫
          (x ▷ (N ⊗ E) ≫ M ◁ ε_ E N) ▷ B ⊗≫ ε_ B M := by rw [tensorHom_def']; dsimp only [cap]; monoidal
      _ = _ := by rw [← whisker_exchange]; dsimp only [v, pivotalCap, x, y, B, E, M, N]; monoidal
  change closeStrand (η_ X B ⊗≫ (X ◁ u) ▷ B ⊗≫ 𝟙 ((X ⊗ Y) ⊗ E ⊗ B)) ((x ⊗ₘ y) ▷ (E ⊗ B) ≫ cap)
    ((Z.2.β (X ⊗ Y)).hom ≫ (X ⊗ Y) ◁ f ≫ (ρ_ _).hom) = _
  rw [cv, Z.2.monoidal]
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ X B ⊗≫
        (((Z.1 ⊗ X) ◁ u ≫ (Z.2.β X).hom ▷ (Y ⊗ E)) ▷ B) ⊗≫
        (X ◁ (g ▷ E)) ▷ B ⊗≫ (X ◁ v) ▷ B ⊗≫ pivotalCap p X := by
      dsimp only [closeStrand, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso, whiskerRightIso, g, B, E]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [transfer, closeStrand, u, v, g, B, E]
      monoidal

omit [RightRigidCategory C] in
theorem closeStrand_precomp {Z Z' X E : C} (u : 𝟙_ C ⟶ X ⊗ E) (v : X ⊗ E ⟶ 𝟙_ C)
    (g : Z' ⊗ X ⟶ X) (k : Z ⟶ Z') :
    closeStrand u v (k ▷ X ≫ g) = k ≫ closeStrand u v g := by
  unfold closeStrand
  calc
    _ = 𝟙 Z ⊗≫ (Z ◁ u ≫ k ▷ (X ⊗ E)) ⊗≫ g ▷ E ⊗≫ v := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Transfer is natural with respect to every central morphism. -/
theorem transfer_precomp (p : PivotalStructure C) (X : C) {Z Z' : Center C} (g : Z ⟶ Z')
    (f : Z'.1 ⟶ 𝟙_ C) : transfer p X Z (g.f ≫ f) = g.f ≫ transfer p X Z' f := by
  unfold transfer
  rw [← closeStrand_precomp, whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
    ← g.comm X]
  simp only [Category.assoc]

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D]
  [Fintype (SimpleClass D)] (p : PivotalStructure D)

/-- The central endomorphism of the induced unit corresponding to a loop
labelled X, via the central induction adjunction. -/
def transferEnd (X : D) : centralInductionObj k (𝟙_ D) ⟶ centralInductionObj k (𝟙_ D) :=
  let a := (inductionAdjunction (C := D) k).2
  (a.homEquiv _ _) (transfer p X _ (a.counit.app _))

theorem transferEnd_counit (X : D) :
    let a := (inductionAdjunction (C := D) k).2
    (transferEnd k p X).f ≫ a.counit.app (𝟙_ D) = transfer p X _ (a.counit.app _) :=
  ((inductionAdjunction (C := D) k).2.homEquiv _ _).symm_apply_apply _

/-- Composition of central endomorphisms corresponds to tensoring their loop labels. -/
theorem transferEnd_tensor (X Y : D) :
    transferEnd k p (X ⊗ Y) = transferEnd k p Y ≫ transferEnd k p X := by
  let a := (inductionAdjunction (C := D) k).2
  apply (a.homEquiv _ _).symm.injective
  change (transferEnd k p (X ⊗ Y)).f ≫ a.counit.app _ = ((transferEnd k p Y).f ≫ (transferEnd k p X).f) ≫ a.counit.app _
  rw [Category.assoc, transferEnd_counit, transferEnd_counit, transfer_tensor, ← transferEnd_counit k p Y]
  exact transfer_precomp p X (transferEnd k p Y) _
end Fusion
end CatLib.FusionCenter
