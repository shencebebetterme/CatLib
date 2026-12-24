/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:56:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Parameters
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Tensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Separating a variable by the universal coend family

Given an arbitrary universal family `p : L i ⟶ B i ⊗ p.obj`, expand
a cochain by feeding this family into its source. The isomorphism
`b` allows the output parameters to be reassociated.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {I : Type*} [Category* I] {L B H : I ⥤ D} {R Q : D} {n : ℕ}
variable (p : HopfDouble.Universal L B) (b : B ⋙ tensorRight R ≅ H)

/-- An additional naturality condition on the variable being separated. -/
def Indexed (t : ∀ i : I, Family F n (L.obj i) (H.obj i) Q) : Prop :=
  ∀ {i j : I} (f : i ⟶ j),
    change (L.map f) (𝟙 _) (t j) = change (𝟙 _) (H.map f) (t i)

/-- Apply the universal family before the variables in the word. -/
def spread (t : Family F n p.obj R Q) (i : I) : Family F n (L.obj i) (H.obj i) Q :=
  prepend (B.obj i) (p.part.app i) (b.hom.app i) t

theorem spread_indexed (t : Family F n p.obj R Q) : Indexed (spread p b t) := by
  intro i j f
  have e : B.map f ▷ R ≫ b.hom.app j = b.hom.app i ≫ H.map f := b.hom.naturality f
  unfold spread
  rw [change_prepend, change_prepend, id_comp, comp_id, p.part.natural, prepend_slide, e]

/-- The reassociation of the output when fixing one more variable. -/
def shiftIso (X : D) : B ⋙ tensorRight (R ⊗ X) ≅ H ⋙ tensorRight X :=
  NatIso.ofComponents (fun i => (α_ (B.obj i) R X).symm ≪≫
    whiskerRightIso (b.app i) X) (by
    intro i j f
    change B.map f ▷ (R ⊗ X) ≫ (α_ (B.obj j) R X).inv ≫ b.hom.app j ▷ X =
      (_ ≫ _) ≫ H.map f ▷ X
    have e : B.map f ▷ R ≫ b.hom.app j = b.hom.app i ≫ H.map f := b.hom.naturality f
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, e,
      comp_whiskerRight, assoc]
    rfl)

theorem Indexed.head {t : ∀ i, Family F (n+1) (L.obj i) (H.obj i) Q}
    (e : Indexed t) (X : C) :
    Indexed (L := L ⋙ tensorRight (F.obj X)) (H := H ⋙ tensorRight (F.obj X))
      (n := n) (F := F) (fun i => atHead (t i) X) := by
  intro i j f
  have h := congrArg (fun s => atHead s X) (e f)
  change change (L.map f ▷ F.obj X) (𝟙 (H.obj j) ▷ F.obj X) (atHead (t j) X) =
    change (𝟙 (L.obj i) ▷ F.obj X) (H.map f ▷ F.obj X) (atHead (t i) X) at h
  rw [id_whiskerRight, id_whiskerRight] at h
  exact h

theorem spread_head [RightRigidCategory D] (t : Family F (n+1) p.obj R Q) (i : I) (X : C) :
    atHead (spread p b t i) X =
      spread (p.tensor (F.obj X)) (shiftIso b (F.obj X)) (atHead t X) i := rfl

end CatLib.DavydovYetter.Bar
