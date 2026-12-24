/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:57:08 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Variable
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Recovering the parameter from the remaining natural family

The empty word uses the universal property directly. Each extra
variable tensors that universal family on the right.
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

section
variable (t : ∀ i : I, Family F 0 (L.obj i) (H.obj i) Q)

/-- Unpack the end parameters at the empty word. -/
def atEmpty (h : Indexed t) : HopfDouble.Family L B (R ⊗ Q) where
  app i := t i PUnit.unit ≫ b.inv.app i ▷ Q ≫ (α_ (B.obj i) R Q).hom
  naturality i j f := by
    have e := congrFun (h f) PUnit.unit
    change L.map f ≫ t j PUnit.unit ≫ 𝟙 (H.obj j) ▷ Q =
      𝟙 (L.obj i) ≫ t i PUnit.unit ≫ H.map f ▷ Q at e
    erw [id_whiskerRight, comp_id, id_comp] at e
    have u : H.map f ≫ b.inv.app j = b.inv.app i ≫ B.map f ▷ R := b.inv.naturality f
    change L.map f ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ B.map f ▷ (R ⊗ Q)
    erw [← assoc, e, assoc, ← comp_whiskerRight_assoc, u, comp_whiskerRight, assoc,
      associator_naturality_left, assoc, assoc]

theorem atEmpty_spread (s : Family F 0 p.obj R Q) :
    atEmpty b (spread p b s) (spread_indexed p b s) =
      p.part.post (s PUnit.unit) := by
  ext i
  change (p.part.app i ≫ B.obj i ◁ s PUnit.unit ≫ (α_ _ _ _).inv ≫ b.hom.app i ▷ Q) ≫
    b.inv.app i ▷ Q ≫ (α_ _ _ _).hom = p.part.app i ≫ B.obj i ◁ s PUnit.unit
  simp only [assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight,
    id_comp, product, Iso.inv_hom_id, comp_id]

theorem spread_atEmpty (h : Indexed t) :
    spread p b (n := 0) (F := F) (Q := Q) (fun _ => p.desc (atEmpty b t h)) = t := by
  funext i w
  change p.part.app i ≫ B.obj i ◁ p.desc (atEmpty b t h) ≫ (α_ _ _ _).inv ≫
    b.hom.app i ▷ Q = t i PUnit.unit
  rw [← assoc, p.fac]
  change (_ ≫ b.inv.app i ▷ Q ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ b.hom.app i ▷ Q = _
  simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id_app,
    id_whiskerRight, comp_id]

end

variable [RightRigidCategory D]

theorem spread_injective : Function.Injective (spread p b (F := F) (n := n) (Q := Q)) := by
  induction n generalizing L H R with
  | zero =>
    intro s t e
    funext w
    apply (p.bij _).1
    change p.part.post (s PUnit.unit) = p.part.post (t PUnit.unit)
    rw [← atEmpty_spread p b s, ← atEmpty_spread p b t]
    ext i
    simp only [atEmpty, e]
  | succ n ih =>
    intro s t e
    funext w
    have eq := congrArg (fun z : ∀ i : I, Family F (n+1) (L.obj i) (H.obj i) Q =>
      fun i => atHead (z i) w.1) e
    have u : atHead s w.1 = atHead t w.1 := by
      apply ih (p.tensor (F.obj w.1)) (shiftIso b (F.obj w.1))
      exact eq
    exact congrFun u w.2

theorem spread_surjective {t : ∀ i : I, Family F n (L.obj i) (H.obj i) Q} (h : Indexed t) :
    ∃ s, spread p b s = t := by
  induction n generalizing L H R with
  | zero => exact ⟨_, spread_atEmpty p b t h⟩
  | succ n ih =>
    choose s e using fun X => ih (p.tensor (F.obj X)) (shiftIso b (F.obj X)) (h.head X)
    refine ⟨fun w => s w.1 w.2, ?_⟩
    funext i w
    exact congrFun (congrFun (e w.1) i) w.2

end CatLib.DavydovYetter.Bar
