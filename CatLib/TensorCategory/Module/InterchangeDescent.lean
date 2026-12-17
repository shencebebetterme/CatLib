/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:07:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleFunctors
public import CatLib.CategoryTheory.Abelian.Deligne

/-! # Interchange from squares on generators

Let `J` carry both lineators. The bimodule interchange at `x` follows
by comparing the two ways to transport the four objects `x, A · x,
x · B, A · x · B` to a second commuting square. This test only requires
naturality with respect to the reindexing maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C D X Y : Type*} [Category* C] [Category* D] [Category* X] [Category* Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C X] [MonoidalLeftAction C Y] [MonoidalRightAction D X] [MonoidalRightAction D Y]
    [BimoduleCategory C D X] [BimoduleCategory C D Y] (J : X ⥤ Y) [J.LeftLinear C] [J.LeftLinear Dᴹᵒᵖ]

/-- The interchange equation at one object, with the two acting objects fixed. -/
def InterchangeAt (A : C) (x : X) (B : D) : Prop :=
  μₗ (actionRight Y B) A (J.obj x) ≫ μₗ J A x ⊵ᵣ B ≫ μₗ J (mop B) (A ⊙ₗ x) =
    A ⊴ₗ μₗ J (mop B) x ≫ μₗ J A (x ⊙ᵣ B) ≫ J.map (μₗ (actionRight X B) A x)

/-- A comparison preserving the two sides of a commuting action square
forces the interchange of `J` at the original vertex. -/
theorem interchangeAt_of_square (A : C) (B : D) {x xl xr xlr : X} {y yl yr ylr : Y}
    (l : A ⊙ₗ x ≅ xl) (r : x ⊙ᵣ B ≅ xr)
    (l' : A ⊙ₗ xr ≅ xlr) (r' : xl ⊙ᵣ B ≅ xlr)
    (a : A ⊙ₗ y ≅ yl) (b : y ⊙ᵣ B ≅ yr)
    (a' : A ⊙ₗ yr ≅ ylr) (b' : yl ⊙ᵣ B ≅ ylr)
    (e : J.obj x ≅ y) (el : J.obj xl ≅ yl) (er : J.obj xr ≅ yr) (elr : J.obj xlr ≅ ylr)
    (sq : μₗ (actionRight X B) A x ≫ l.hom ⊵ᵣ B ≫ r'.hom = A ⊴ₗ r.hom ≫ l'.hom)
    (sq' : μₗ (actionRight Y B) A y ≫ a.hom ⊵ᵣ B ≫ b'.hom = A ⊴ₗ b.hom ≫ a'.hom)
    (hl : μₗ J A x ≫ J.map l.hom ≫ el.hom = A ⊴ₗ e.hom ≫ a.hom)
    (hr : μₗ J (mop B) x ≫ J.map r.hom ≫ er.hom = e.hom ⊵ᵣ B ≫ b.hom)
    (hl' : μₗ J A xr ≫ J.map l'.hom ≫ elr.hom = A ⊴ₗ er.hom ≫ a'.hom)
    (hr' : μₗ J (mop B) xl ≫ J.map r'.hom ≫ elr.hom = el.hom ⊵ᵣ B ≫ b'.hom) :
    InterchangeAt J A x B := by
  unfold InterchangeAt
  apply (cancel_mono (J.map (l.hom ⊵ᵣ B) ≫ J.map r'.hom ≫ elr.hom)).mp
  have n : μₗ J (mop B) (A ⊙ₗ x) ≫ J.map (l.hom ⊵ᵣ B) =
      J.map l.hom ⊵ᵣ B ≫ μₗ J (mop B) xl := (μₗ_naturality_right J (mop B) l.hom).symm
  have q : μₗ (actionRight Y B) A (J.obj x) ≫ (A ⊴ₗ e.hom) ⊵ᵣ B =
      A ⊴ₗ (e.hom ⊵ᵣ B) ≫ μₗ (actionRight Y B) A y :=
    (μₗ_naturality_right (actionRight Y B) A e.hom).symm
  simp only [Category.assoc]
  rw [reassoc_of% n, hr', ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Category.assoc, hl, MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% q, sq']
  rw [← J.map_comp_assoc, ← J.map_comp_assoc, Category.assoc (μₗ (actionRight X B) A x),
    sq, J.map_comp, Category.assoc, ← μₗ_naturality_right_assoc, hl',
    ← MonoidalLeftAction.actionHomRight_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hr]

open MonoidalLeftAction
variable {I k : Type*} [Field k] [Abelian X] [Abelian Y] [Linear k X] [Linear k Y]

/-- It is sufficient to prove the interchange equation on a detecting family. -/
theorem interchange_of_generators (G : I → X)
    (ext : ∀ {F H : X ⥤ Y}, rightExactLinear k X Y F → rightExactLinear k X Y H →
      ∀ {s t : F ⟶ H}, (∀ i, s.app (G i) = t.app (G i)) → s = t)
    (hJ : rightExactLinear k X Y J)
    (A : C) (B : D)
    (hA : rightExactLinear k X X (actionLeft X A))
    (hB : rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (hA' : rightExactLinear k Y Y (actionLeft Y A))
    (hB' : rightExactLinear k Y Y (MonoidalRightAction.actionRight Y B))
    (h : ∀ i, InterchangeAt J A (G i) B) (x : X) : InterchangeAt J A x B := by
  let R := MonoidalRightAction.actionRight X B
  let L := actionLeft X A
  let R' := MonoidalRightAction.actionRight Y B
  let L' := actionLeft Y A
  let l : (J ⋙ R' ⋙ L') ⟶ (L ⋙ R ⋙ J) := {
    app z := μₗ R' A (J.obj z) ≫ μₗ J A z ⊵ᵣ B ≫ μₗ J (mop B) (A ⊙ₗ z)
    naturality := by
      intro z z' f
      change A ⊴ₗ R'.map (J.map f) ≫ _ = _ ≫ J.map (mop B ⊴ₗ (A ⊴ₗ f))
      simp only [Category.assoc]
      erw [μₗ_naturality_right_assoc R' A, ← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_naturality_right,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, μₗ_naturality_right J (mop B)] }
  let r : (J ⋙ R' ⋙ L') ⟶ (L ⋙ R ⋙ J) := {
    app z := A ⊴ₗ μₗ J (mop B) z ≫ μₗ J A (z ⊙ᵣ B) ≫ J.map (μₗ R A z)
    naturality := by
      intro z z' f
      change A ⊴ₗ (mop B ⊴ₗ J.map f) ≫ _ = _ ≫ J.map (R.map (A ⊴ₗ f))
      simp only [Category.assoc]
      erw [← MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right J (mop B), MonoidalLeftAction.actionHomRight_comp,
        Category.assoc, μₗ_naturality_right_assoc J A, ← J.map_comp, μₗ_naturality_right R A,
        J.map_comp]
      rfl }
  have q := ext (rightExactLinear_comp k Y hJ (rightExactLinear_comp k Y hB' hA'))
    (rightExactLinear_comp k Y hA (rightExactLinear_comp k Y hB hJ)) (s := l) (t := r) h
  exact NatTrans.congr_app q x

end CatLib
