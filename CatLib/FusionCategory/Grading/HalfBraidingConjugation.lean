/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:10:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Transporting a morphism past a test object

Moving a morphism through two central structures makes sense without
any centrality assumption on the morphism. The formulas keep track of
the order of the tests and the order of the central strands separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralTransport
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [MonoidalCategory C] {Z W U V : Center C}

/-- Conjugation using the two half-braidings. -/
def conjugate (Z W : Center C) (f : Z.1 ⟶ W.1) (X : C) : Z.1 ⊗ X ⟶ W.1 ⊗ X :=
  (Z.2.β X).hom ≫ X ◁ f ≫ (W.2.β X).inv

@[reassoc] theorem conjugate_comm (f : Z.1 ⟶ W.1) (X : C) :
    conjugate Z W f X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f := by
  simp only [conjugate, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem conjugate_eq_iff (f a : Z.1 ⟶ W.1) (X : C) :
    conjugate Z W f X = a ▷ X ↔ a ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f := by
  rw [← conjugate_comm (Z := Z) (W := W), cancel_mono, eq_comm]

@[reassoc] theorem conjugate_natural (f : Z.1 ⟶ W.1) {X Y : C} (i : X ⟶ Y) :
    Z.1 ◁ i ≫ conjugate Z W f Y = conjugate Z W f X ≫ W.1 ◁ i := by
  apply (cancel_mono (W.2.β Y).hom).mp
  rw [Category.assoc, Category.assoc, conjugate_comm, Z.2.naturality_assoc,
    W.2.naturality, conjugate_comm_assoc, whisker_exchange]

/-- A coefficient transported through the second test can then be
transported through the first. -/
theorem conjugate_tensor (f a : Z.1 ⟶ W.1) (X Y : C) (h : conjugate Z W f Y = a ▷ Y) :
    conjugate Z W f (X ⊗ Y) = (α_ _ _ _).inv ≫ conjugate Z W a X ▷ Y ≫ (α_ _ _ _).hom := by
  apply (cancel_mono (W.2.β (X ⊗ Y)).hom).mp
  rw [conjugate_comm, Z.2.monoidal, W.2.monoidal]
  have hy := (conjugate_eq_iff f a Y).mp h
  calc
    _ = 𝟙 _ ⊗≫ (Z.2.β X).hom ▷ Y ⊗≫ X ◁ ((Z.2.β Y).hom ≫ Y ◁ f) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (conjugate Z W a X ≫ (W.2.β X).hom) ▷ Y ⊗≫ X ◁ (W.2.β Y).hom ⊗≫ 𝟙 _ := by
      rw [← hy, conjugate_comm]
      monoidal
    _ = _ := by monoidal

/-- Transport acts tensorwise on two independent morphisms. -/
theorem tensor_comm (f a : Z.1 ⟶ W.1) (p b : U.1 ⟶ V.1) (X : C)
    (hf : a ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f)
    (hp : b ▷ X ≫ (V.2.β X).hom = (U.2.β X).hom ≫ X ◁ p) :
    (a ⊗ₘ b) ▷ X ≫ ((W ⊗ V).2.β X).hom =
      ((Z ⊗ U).2.β X).hom ≫ X ◁ (f ⊗ₘ p) := by
  simp only [Center.tensor_fst, Center.tensor_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  simp only [tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ Z.1 ◁ (b ▷ X) ⊗≫ (a ▷ (V.1 ⊗ X) ≫ W.1 ◁ (V.2.β X).hom) ⊗≫
      (W.2.β X).hom ▷ V.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ (b ▷ X ≫ (V.2.β X).hom) ⊗≫ (a ▷ X ≫ (W.2.β X).hom) ▷ V.1 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ (U.2.β X).hom ⊗≫ ((Z.1 ⊗ X) ◁ p ≫ (Z.2.β X).hom ▷ V.1) ⊗≫
      (X ◁ f) ▷ V.1 ⊗≫ 𝟙 _ := by rw [hf, hp]; monoidal
    _ = _ := by rw [whisker_exchange (Z.2.β X).hom p]; monoidal

end CatLib.CentralTransport
