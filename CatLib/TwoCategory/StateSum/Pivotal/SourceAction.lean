/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:00:45 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition

/-! # The action of an endomorphism of the source identity

Whiskering by the strand and transporting along its left unitor realizes
an endomorphism of the identity as a natural endomorphism on each hom
category. This is the action that occurs in iterated right planar traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {A X : B} {p q : A ⟶ X}

/-- Insert `z : 𝟙 A ⟶ 𝟙 A` at the source of `p : A ⟶ X` using the left unitor. -/
def sourceAction (z : 𝟙 A ⟶ 𝟙 A) (p : A ⟶ X) : p ⟶ p :=
  (λ_ p).inv ≫ z ▷ p ≫ (λ_ p).hom

@[reassoc]
theorem sourceAction_naturality (z : 𝟙 A ⟶ 𝟙 A) (u : p ⟶ q) :
    sourceAction z p ≫ u = u ≫ sourceAction z q := by
  simp only [sourceAction, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

@[simp] theorem sourceAction_id (p : A ⟶ X) : sourceAction (𝟙 (𝟙 A)) p = 𝟙 p := by
  simp [sourceAction]

/-- The scalar action at the source agrees with ordinary scalar multiplication. -/
theorem sourceAction_smul {k : Type*} [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
    (r : k) (z : 𝟙 A ⟶ 𝟙 A) (p : A ⟶ X) :
    sourceAction (r • z) p = r • sourceAction z p := by
  rw [sourceAction, LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- Close the reversed strand `q*` first in the right trace of `q* ≫ p`.
This inserts the left trace of `q` at the source of `p`. -/
theorem Compatible.right_star_comp {P : Planar B} (c : Compatible P) (q p : A ⟶ X) :
    (P.dual ((P.dual q).star ≫ p)).right (𝟙 _) =
      (P.dual p).right (sourceAction ((P.dual q).left (𝟙 q)) p) := by
  rw [(c.comp _ _).right, ← id_whiskerRight (P.dual q).star p, Ambi.comp_right,
    (c.flip q).right]
  simp [Ambi.right, Ambi.flip, Ambi.left, sourceAction]

end CatLib.TwoCategory.StateSum
