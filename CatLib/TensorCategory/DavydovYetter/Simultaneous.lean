/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:41:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Inputs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Simultaneous and separate naturality on tuples
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

theorem change_act (a : P' ⟶ P) (b : R ⟶ R') (t : Family F n P R Q) (x : Word C n) :
    change a b t x = act F a (ids n x) ≫ t x ≫ act F b (ids n x) ▷ Q := by
  induction n generalizing P P' R R' with
  | zero => rfl
  | succ n ih =>
    simp only [change, ids, act, F.map_id, tensorHom_id]
    exact ih _ _ (atHead t x.1) x.2

@[reassoc]
theorem act_after (a : P ⟶ P') {x y : Word C n} (f : Maps n x y) :
    act F a (ids n x) ≫ act F (𝟙 P') f = act F a f := by
  rw [act_join, comp_id, show join n (ids n x) f = f from
    id_comp (show (⟨x⟩ : Tuple C n) ⟶ ⟨y⟩ from f)]

@[reassoc]
theorem act_before (a : P ⟶ P') {x y : Word C n} (f : Maps n x y) :
    act F (𝟙 P) f ≫ act F a (ids n y) = act F a f := by
  rw [act_join, id_comp, show join n f (ids n y) = f from
    comp_id (show (⟨x⟩ : Tuple C n) ⟶ ⟨y⟩ from f)]

theorem head_iff (t : Family F (n+1) P R Q) {X Y : C} (f : X ⟶ Y) :
    change (P ◁ F.map f) (𝟙 _) (atHead t Y) =
        change (𝟙 _) (R ◁ F.map f) (atHead t X) ↔
      ∀ x : Word C n, act F (P ◁ F.map f) (ids n x) ≫ t (Y,x) =
        t (X,x) ≫ act F (R ◁ F.map f) (ids n x) ▷ Q := by
  rw [funext_iff]
  simp only [change_act, act_ids, id_whiskerRight, id_comp, comp_id, atHead]

/-- Separate naturality as used by the multilinear differential agrees
with naturality on the product category. -/
theorem natural_iff (t : Family F n P R Q) :
    Natural t ↔ ∀ {x y : Word C n} (f : Maps n x y),
      act F (𝟙 P) f ≫ t y = t x ≫ act F (𝟙 R) f ▷ Q := by
  induction n generalizing P R with
  | zero =>
    refine ⟨fun _ x y f => ?_, fun _ => True.intro⟩
    cases x
    cases y
    change 𝟙 P ≫ _ = _ ≫ 𝟙 R ▷ Q
    rw [id_whiskerRight, comp_id, id_comp]
  | succ n ih =>
    constructor
    · rintro h ⟨X, x⟩ ⟨Y, y⟩ ⟨g, f⟩
      have he := (head_iff t g).mp (h.2 g) x
      have ht := (ih (atHead t Y)).mp (h.1 Y) f
      simp only [act, id_tensorHom]
      rw [← act_after (P ◁ F.map g) f, assoc, ht, ← assoc, he,
        assoc, ← comp_whiskerRight, act_after]
    · intro h
      refine ⟨fun X => (ih (atHead t X)).mpr ?_, fun {X Y} g => (head_iff t g).mpr ?_⟩
      · intro x y f
        have e := h (x := (X,x)) (y := (X,y)) (𝟙 X, f)
        simp only [act, F.map_id, id_tensorHom, whiskerLeft_id] at e
        exact e
      · intro x
        have e := h (x := (X,x)) (y := (Y,x)) (g, ids n x)
        simp only [act, id_tensorHom] at e
        exact e

end Inputs
end CatLib.DavydovYetter.Bar
