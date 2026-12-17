/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:55:30 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Square

/-! # Modifications are determined on a condensation generator

For arbitrary pseudofunctors and pseudonatural transformations, the
component at `G` may be any 2-cell commuting with the loop comparisons.
The formula for its extension uses no linearity of the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u w' v' u'
variable {B : Type u} [Bicategory.{w,v} B] {D : Type u'} [Bicategory.{w',v'} D]
    {F H : B ⥤ᵖ D} {η θ : F ⟶ H} {G X Y Z : B}

/-- Evaluation of modifications at `G`, retaining compatibility with
all actions by the loops `a : G ⟶ G`. -/
abbrev LoopComponent (G : B) (η θ : F ⟶ H) :=
  { t : η.app G ⟶ θ.app G // ∀ a : G ⟶ G, Square a t t }

/-- Extend a compatible 2-cell to a given retract of the generator. -/
def atRetract (c : Condensation G X) (t : η.app G ⟶ θ.app G) :
    η.app X ⟶ θ.app X :=
  retractRight (c.map H) (backward c.g t)

/-- The extension satisfies naturality on all arrows from `G`. -/
theorem atRetract_square (c : Condensation G X) (t : η.app G ⟶ θ.app G)
    (w : ∀ a : G ⟶ G, Square a t t) (f : G ⟶ X) :
    Square f t (atRetract c t) :=
  (square_iff_forward _ _ _).mpr
    (recover (c.map H) (backward c.g t) (F.map f) (forward f t)
      ((square_comp_iff f c.g t t).mp (w _)))

/-- Any compatible extension must agree with the retract formula. -/
theorem atRetract_eq (c : Condensation G X) (t : η.app G ⟶ θ.app G)
    (x : η.app X ⟶ θ.app X) (e : Square c.g x t) : atRetract c t = x := by
  rw [square_iff_backward] at e
  unfold atRetract
  erw [e]
  exact (c.map H).recover_whiskerRight x

variable (h : ∀ X : B, Nonempty (Condensation G X))

/-- The modification reconstructed from a single equivariant 2-cell. -/
def extend (t : η.app G ⟶ θ.app G) (w : ∀ a : G ⟶ G, Square a t t) : η ⟶ θ where
  as := {
    app X := atRetract (h X).some t
    naturality {X _} f := cancel_square (h X).some f
      (atRetract_square _ t w _) (atRetract_square _ t w _) }

@[simp] theorem extend_app (t : η.app G ⟶ θ.app G) (w : ∀ a : G ⟶ G, Square a t t) :
    (extend h t w).as.app G = t :=
  atRetract_eq (h G).some t t (w _)

/-- Higher Eilenberg–Watts on modifications, in a form valid for any
bicategory with a generator under one-step condensations. -/
def modificationEquiv (η θ : F ⟶ H) : (η ⟶ θ) ≃ LoopComponent G η θ where
  toFun m := ⟨m.as.app G, fun a => m.as.naturality a⟩
  invFun t := extend h t.1 t.2
  left_inv m := StrongTrans.homCategory.ext fun X =>
    atRetract_eq (h X).some _ _ (m.as.naturality _)
  right_inv t := Subtype.ext (extend_app h t.val t.property)

include h in
theorem modification_ext {s t : η ⟶ θ} (w : s.as.app G = t.as.app G) : s = t :=
  (modificationEquiv h η θ).injective (by apply Subtype.ext; exact w)

end CatLib.TwoCategory.Morita
