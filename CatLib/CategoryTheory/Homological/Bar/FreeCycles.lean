/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:44:56 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ProjectiveClass

/-! # Exactness of the bar resolution for any comonad

The signed contraction in GHS (2.18) uses additivity of the comonad.
For Lemma 2.10 itself no such hypothesis is needed. Subtract a
degenerate boundary to kill the first face and descend one degree,
retaining all vanishing conditions on maps out of the argument.
In degree zero we subtract the lift of the zero map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (T : Comonad C) [Preadditive C]
local notation "G" => T.toFunctor
local notation "ε" => T.ε

variable {V X : C}

/-- The first degeneracy followed by the boundary cancels two adjacent faces. -/
private theorem degenerate_boundary (n : ℕ) (X : C) :
    (power G (n+1)).map (T.δ.app X) ≫ d ε (n+2) X =
      d ε n (T.obj X) ≫ (power G n).map (T.δ.app X) := by
  rw [d_succ ε (n+1), Preadditive.comp_sub, map_succ (n := n+1),
    ← CategoryTheory.Functor.map_comp, T.right_counit, CategoryTheory.Functor.map_id,
    d_succ ε n, Preadditive.comp_sub, ← CategoryTheory.Functor.map_comp, T.left_counit,
    CategoryTheory.Functor.map_id, sub_sub_cancel]
  exact natural ε n (T.δ.app X)

omit [Preadditive C] in
private theorem insert (f : T.obj V ⟶ X) :
    T.δ.app V ≫ T.map f ≫ T.ε.app X = f := by
  rw [T.ε.naturality, ← assoc, T.left_counit, id_comp]
  rfl

private theorem first_boundary (b : T.obj V ⟶ T.obj X) (hb : b ≫ T.ε.app X = 0) :
    ∃ x : T.obj V ⟶ term G 2 X, x ≫ d ε 1 X = b ∧
      ∀ ⦃Z : C⦄ (e : X ⟶ Z), b ≫ T.map e = 0 → x ≫ (power G 2).map e = 0 := by
  refine ⟨(T.δ.app V ≫ T.map (0 : T.obj V ⟶ T.obj X)) - T.δ.app V ≫ T.map b, ?_, ?_⟩
  · change _ ≫ ((show T.obj (T.obj X) ⟶ T.obj X from T.map (T.ε.app X)) -
      (show T.obj (T.obj X) ⟶ T.obj X from T.ε.app (T.obj X))) = b
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.sub_comp,
      assoc, assoc, assoc, assoc, insert, insert, ← T.map_comp, ← T.map_comp,
      hb, zero_comp, sub_self, sub_sub_cancel]
  · intro Z e he
    change _ ≫ T.map (T.map e) = 0
    rw [Preadditive.sub_comp, assoc, assoc, ← T.map_comp, ← T.map_comp, he,
      zero_comp, sub_self]

/-- Fill a cycle, preserving every condition that it vanish after
applying a morphism to its argument. -/
theorem fill (n : ℕ) (b : T.obj V ⟶ term G (n+1) X) (hb : b ≫ d ε n X = 0) :
    ∃ x : T.obj V ⟶ term G (n+2) X, x ≫ d ε (n+1) X = b ∧
      ∀ ⦃Z : C⦄ (e : X ⟶ Z), b ≫ (power G (n+1)).map e = 0 →
        x ≫ (power G (n+2)).map e = 0 := by
  induction n generalizing X with
  | zero => exact first_boundary T b hb
  | succ n ih =>
    let y : T.obj V ⟶ term G (n+2) (T.obj X) := b ≫ (power G (n+1)).map (T.δ.app X)
    have hy {Z : C} (e : X ⟶ Z) (he : b ≫ (power G (n+2)).map e = 0) :
        y ≫ (power G (n+3)).map e = 0 := by
      dsimp only [y]
      rw [assoc, map_succ (n := n+2), map_succ (n := n+1),
        ← CategoryTheory.Functor.map_comp]
      erw [← T.δ.naturality e, CategoryTheory.Functor.map_comp,
        ← assoc]
      exact (congrArg (· ≫ (power G (n+1)).map (T.δ.app Z)) he).trans zero_comp
    let z := b - y ≫ d ε (n+2) X
    have hz : z ≫ (power G (n+1)).map (T.ε.app X) = 0 := by
      rw [d_succ, Preadditive.comp_sub, sub_eq_zero] at hb
      dsimp only [z, y]
      rw [Preadditive.sub_comp, assoc b _ (d ε (n+2) X), degenerate_boundary, assoc, assoc,
        map_succ G n (T.ε.app X),
        ← CategoryTheory.Functor.map_comp, T.right_counit, CategoryTheory.Functor.map_id,
        comp_id, sub_eq_zero]
      exact hb
    have hz' : z ≫ d ε n (T.obj X) = 0 := by
      have h : z ≫ d ε (n+1) X = 0 := by
        dsimp only [z]
        rw [Preadditive.sub_comp, hb, assoc, d_comp_d, comp_zero, sub_zero]
      rw [d_succ, Preadditive.comp_sub, sub_eq_zero, hz] at h
      exact h.symm
    obtain ⟨t, ht, ht'⟩ := ih z hz'
    refine ⟨y - t, ?_, ?_⟩
    · rw [Preadditive.sub_comp]
      have eq : t ≫ d ε (n+2) X = 0 - z := by
        rw [d_succ, Preadditive.comp_sub, ht' (T.ε.app X) hz, ht]
      rw [eq, zero_sub, sub_neg_eq_add, add_comm _ z, sub_add_cancel]
    · intro Z e he
      rw [Preadditive.sub_comp, hy e he, zero_sub, neg_eq_zero]
      apply ht' (T.map e)
      change z ≫ (power G (n+2)).map e = 0
      dsimp only [z]
      rw [Preadditive.sub_comp, he, assoc, ← natural, ← assoc, hy e he, zero_comp, sub_zero]

/-- GHS Lemma 2.10 with no additivity assumption on the comonad. -/
theorem comonadResolves (X : C) : (augmented ε X).ComonadResolves T where
  projective n := by
    induction n generalizing X with
    | zero => exact split_free T X
    | succ n ih => exact ih (T.obj X)
  first V b := ⟨T.δ.app V ≫ T.map b, by rw [assoc]; exact insert T b⟩
  exact n V b hb := by
    obtain ⟨x, hx, -⟩ := fill T (X := X) n b hb
    exact ⟨x, hx⟩

end CatLib.Bar
