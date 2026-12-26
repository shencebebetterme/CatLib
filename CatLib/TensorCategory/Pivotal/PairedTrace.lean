/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PartialTrace

/-! # Balanced traces on a tensor product of two simples

Closing an endomorphism on opposite sides can be done in either order.
On two simple objects, Schur's lemma and equality of their two dimensions
then identify the two closures of every endomorphism of their tensor product.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem tensorLeftPairing {X Y : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (y : Y ≅ ((Yᘁ : C)ᘁ : C))
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    let q := ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)
    let a := ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C))
      (Y₁ := ((Yᘁ : C)ᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))
    let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    (leftQuantumTrace (f ≫ s.hom)).asHom =
      q.coevaluation' ≫ (f ≫ (x.hom ⊗ₘ y.hom)) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ a.evaluation' := by
  intro q a s
  let e := rightDualTensorIso X Y
  let h := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  have cup := rightDualIso_coevaluation (HasRightDual.exact (X := X ⊗ Y)) q
  have cap := rightDualIso_evaluation a (HasRightDual.exact (X := (Yᘁ : C) ⊗ (Xᘁ : C)))
  change h.inv ▷ _ ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) _ = _ at cap
  change η_ (X ⊗ Y) _ ≫ (X ⊗ Y) ◁ e.hom = _ at cup
  change η_ (X ⊗ Y) ((X ⊗ Y)ᘁ) ≫ (f ≫ (x.hom ⊗ₘ y.hom) ≫ h.inv ≫ e.homᘁ) ▷ ((X ⊗ Y)ᘁ : C) ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc h.inv e.hom, ← whisker_exchange_assoc (x.hom ⊗ₘ y.hom) e.hom,
    ← whisker_exchange_assoc f e.hom, ← Category.assoc, cup, cap]

private theorem tensorRightPairing {X Y : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (y : Y ≅ ((Yᘁ : C)ᘁ : C))
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    let q := ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)
    let a := ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C))
      (Y₁ := ((Yᘁ : C)ᘁ : C)) (Y₂ := ((Xᘁ : C)ᘁ : C))
    let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    (leftQuantumTrace (fᘁ ≫ s.invᘁ)).asHom =
      a.coevaluation' ≫ ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ ((x.inv ⊗ₘ y.inv) ≫ f) ≫ q.evaluation' := by
  intro q a s
  let e := rightDualTensorIso X Y
  let D := (Yᘁ : C) ⊗ (Xᘁ : C)
  let h := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  have cup := rightDualIso_coevaluation (HasRightDual.exact (X := D)) a
  have cap := rightDualIso_evaluation q (HasRightDual.exact (X := X ⊗ Y))
  change η_ D (Dᘁ) ≫ D ◁ h.hom = _ at cup
  change e.inv ▷ _ ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) = _ at cap
  rw [dualQuantumTrace_eq_closure]
  change (η_ ((X ⊗ Y)ᘁ : C) _ ≫ ((X ⊗ Y)ᘁ : C) ◁ ((rightAdjointMate e.inv ≫ h.hom) ≫ (x.inv ⊗ₘ y.inv))) ≫ _ ≫ _ = _
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange_assoc e.inv h.hom, ← whisker_exchange_assoc e.inv (x.inv ⊗ₘ y.inv),
    ← whisker_exchange_assoc e.inv f, cap, ← Category.assoc, cup]

/-- The positive quantum trace on a tensor product can be evaluated by first closing
its right factor with the chosen comparison, then closing the remaining factor. -/
theorem tensorLeftClosure {X Y : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (y : Y ≅ ((Yᘁ : C)ᘁ : C))
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    (leftQuantumTrace (f ≫ s.hom)).asHom =
      η_ X (Xᘁ) ≫ partialTraceRight (η_ Y (Yᘁ)) (bidualCap y) f ▷ (Xᘁ : C) ≫ bidualCap x := by
  refine (tensorLeftPairing x y f).trans ?_
  let B := (Xᘁ : C)
  let E := (Yᘁ : C)
  let M := (Bᘁ : C)
  let N := (Eᘁ : C)
  change (η_ X B ⊗≫ (X ◁ η_ Y E) ▷ B ⊗≫ 𝟙 ((X ⊗ Y) ⊗ E ⊗ B)) ≫
    (f ≫ (x.hom ⊗ₘ y.hom)) ▷ (E ⊗ B) ≫ (𝟙 ((M ⊗ N) ⊗ E ⊗ B) ⊗≫ M ◁ (ε_ E N ▷ B) ⊗≫ ε_ B M) = _
  calc
    _ = η_ X B ⊗≫ (X ◁ η_ Y E) ▷ B ⊗≫ f ▷ (E ⊗ B) ⊗≫ (X ◁ (y.hom ▷ E)) ▷ B ⊗≫
        (x.hom ▷ (N ⊗ E) ≫ M ◁ ε_ E N) ▷ B ⊗≫ ε_ B M := by
      rw [tensorHom_def']
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [partialTraceRight, bidualCap, B, E, M, N]
      monoidal

/-- Evaluate a pivotal trace on a tensor product by closing the right strand first. -/
theorem pivotalTrace_close_right (p : PivotalStructure C) {L B : C} (f : L ⊗ B ⟶ L ⊗ B) :
    let b : B ⟶ ((Bᘁ : C)ᘁ : C) := p.iso.hom.app B
    (leftQuantumTrace (f ≫ p.iso.hom.app (L ⊗ B))).asHom =
      η_ L (Lᘁ) ≫ (𝟙 L ⊗≫ L ◁ η_ B (Bᘁ) ⊗≫ f ▷ (Bᘁ : C) ⊗≫
        L ◁ (b ▷ (Bᘁ : C) ≫ ε_ (Bᘁ : C) ((Bᘁ : C)ᘁ)) ⊗≫ 𝟙 L) ▷ (Lᘁ : C) ≫
        (p.iso.hom.app L ▷ (Lᘁ : C) ≫ ε_ (Lᘁ : C) ((Lᘁ : C)ᘁ)) := by
  intro b
  rw [p.tensor]
  exact tensorLeftClosure (p.iso.app L) (p.iso.app B) f

/-- The negative quantum trace on a tensor product first closes its left factor,
using the cup given by the chosen comparison with its double dual. -/
theorem tensorRightClosure {X Y : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (y : Y ≅ ((Yᘁ : C)ᘁ : C))
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    (leftQuantumTrace (fᘁ ≫ s.invᘁ)).asHom =
      bidualCup y ≫ (Yᘁ : C) ◁ partialTraceLeft (bidualCup x) (ε_ X (Xᘁ)) f ≫ ε_ Y (Yᘁ) := by
  refine (tensorRightPairing x y f).trans ?_
  let B := (Xᘁ : C)
  let E := (Yᘁ : C)
  let M := (Bᘁ : C)
  let N := (Eᘁ : C)
  change (η_ E N ⊗≫ (E ◁ η_ B M) ▷ N ⊗≫ 𝟙 ((E ⊗ B) ⊗ M ⊗ N)) ≫
    (E ⊗ B) ◁ ((x.inv ⊗ₘ y.inv) ≫ f) ≫ (𝟙 ((E ⊗ B) ⊗ X ⊗ Y) ⊗≫ E ◁ (ε_ X B ▷ Y) ⊗≫ ε_ Y E) = _
  calc
    _ = η_ E N ⊗≫ E ◁ (bidualCup x ▷ N ≫ (B ⊗ X) ◁ y.inv) ⊗≫ (E ⊗ B) ◁ f ⊗≫
        E ◁ (ε_ X B ▷ Y) ⊗≫ ε_ Y E := by
      rw [MonoidalCategory.tensorHom_def]
      dsimp only [bidualCup, B, E, M, N]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [partialTraceLeft, bidualCup, B, E, M, N]
      monoidal

end Rigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

include k in
private theorem simpleClosure_eq {X : C} [Simple X] (x : X ≅ ((Xᘁ : C)ᘁ : C))
    (hx : leftQuantumTrace x.hom = leftQuantumTrace (rightAdjointMate x.inv)) (f : X ⟶ X) :
    η_ X (Xᘁ) ≫ f ▷ (Xᘁ : C) ≫ bidualCap x = bidualCup x ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ) := by
  have hl := leftQuantumTrace_eq_closure x (𝟙 X)
  have hr := dualQuantumTrace_eq_closure x (𝟙 X)
  simp only [rightAdjointMate_id, Category.id_comp, id_whiskerRight, whiskerLeft_id] at hl hr
  have h := hl.symm.trans ((congrArg End.asHom hx).trans hr)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  rw [← hc]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp, h]

include k in
/-- A tensor product of two balanced simples has equal twisted traces from
the two sides, for every endomorphism of the product. -/
theorem tensorLift_trace_balanced {X Y : C} [Simple X] [Simple Y]
    (x : X ≅ (doubleDual C).obj X) (y : Y ≅ (doubleDual C).obj Y)
    (hx : leftQuantumTrace x.hom = leftQuantumTrace (rightAdjointMate x.inv))
    (hy : leftQuantumTrace y.hom = leftQuantumTrace (rightAdjointMate y.inv))
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    let t := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    leftQuantumTrace (f ≫ t.hom) = leftQuantumTrace (fᘁ ≫ t.invᘁ) := by
  apply End.ext
  rw [tensorLeftClosure, tensorRightClosure, simpleClosure_eq k x hx, ← simpleClosure_eq k y hy]
  exact partialTrace_interchange _ _ _ _ f

end CatLib.FusionCenter
