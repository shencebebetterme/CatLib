/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:36:50 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Basic

/-! # Right modules in a Gray monoid

This is the handed version of `Gray.Algebra.LeftModule` needed for
Décoppet–Xu, *Local Modules in Braided Monoidal 2-Categories*,
Definition 2.1.1 (https://arxiv.org/abs/2307.02843). The variable
slot is first. All pastings specialize definitionally to the algebra
pastings on the right regular module.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

namespace RightPasting
variable {A X : B} (m : G.obj A A ⟶ A) (i : G.unit ⟶ A) (r : G.obj X A ⟶ X)

open Pasting (insertL insertR)

/-- Act on the first two slots of `(XA)A`. -/
abbrev first := G.R r A

/-- Multiply the final pair. -/
abbrev last (X : B) := G.α X A A ≫ G.L X m

/-- The associativity 2-cell, with common source object `(XA)A`. -/
abbrev Assoc := first G r ≫ r ≅ last G m X ≫ r

/-- The module right unit 2-cell. -/
abbrev Right := insertR G i X ≫ r ≅ 𝟙 X

/-- Contract slots 1 and 2 in `((XA)A)A`. -/
abbrev step₁ := G.R (first G r) A

/-- Contract slots 2 and 3 in `((XA)A)A`. -/
abbrev step₂ (X : B) := G.R (last G m X) A

/-- Contract slots 3 and 4 in `((XA)A)A`. -/
abbrev step₃ (X : B) := G.α (G.obj X A) A A ≫ G.L (G.obj X A) m

/-- Apply action associativity in the first three slots. -/
def outer (a : Assoc G m r) :
    step₁ G r ≫ first G r ≅ step₂ G m X ≫ first G r :=
  eqToIso (G.R_comp (first G r) r A).symm ≪≫
    (G.tensoringRight A).map₂Iso a ≪≫ eqToIso (G.R_comp (last G m X) r A)

/-- The common rebracketing before acting in the last three slots. -/
abbrev shift (A X : B) :=
  G.R (G.α X A A) A ≫ G.α X (G.obj A A) A

theorem middle_last :
    step₂ G m X ≫ last G m X = shift G A X ≫ G.L X (first G m ≫ m) := by
  unfold step₂ last shift first
  rw [G.R_comp, G.L_comp, Category.assoc, Category.assoc, ← Category.assoc (G.R (G.L X m) A),
    G.RL, Category.assoc]

theorem final_last :
    step₃ G m X ≫ last G m X = shift G A X ≫ G.L X (last G m A ≫ m) := by
  unfold step₃ last shift
  rw [Category.assoc, ← Category.assoc (G.L _ _), G.LL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Apply algebra associativity in the final three slots. -/
def inner (a : Assoc G m m) (X : B) : step₂ G m X ≫ last G m X ≅ step₃ G m X ≫ last G m X :=
  pre (shift G A X) ((G.tensoringLeft X).map₂Iso a) (middle_last G m) (final_last G m)

/-- Interchange of the first and last pair of contractions. -/
def disjoint : step₁ G r ≫ last G m X ≅ step₃ G m X ≫ first G r :=
  pre (G.α (G.obj X A) A A) (G.interchanger r m) (by
    unfold step₁ first last
    rw [← Category.assoc, G.RR, Category.assoc]) (by
    unfold step₃
    rw [Category.assoc])

/-- Three reassociations from `((xa)b)c` to `x(a(bc))`. -/
def pentagonLong (a : Assoc G m m) (b : Assoc G m r) :
    step₁ G r ≫ first G r ≫ r ≅ step₃ G m X ≫ last G m X ≫ r :=
  post (outer G m r b) r (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (step₂ G m X) b ≪≫
    post (inner G m a X) r (Category.assoc ..).symm (Category.assoc ..).symm

/-- Two reassociations, with the Gray interchange in between. -/
def pentagonShort (b : Assoc G m r) :
    step₁ G r ≫ first G r ≫ r ≅ step₃ G m X ≫ last G m X ≫ r :=
  whiskerLeftIso (step₁ G r) b ≪≫
    post (disjoint G m r) r (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (step₃ G m X) b

/-- Insert the unit in the middle of `XA`. -/
abbrev middle (X : B) := G.R (insertR G i X) A

theorem middle_act :
    middle G i X ≫ last G m X = G.L X (insertL G i A ≫ m) := by
  unfold middle insertL insertR last
  rw [G.R_comp, Category.assoc, ← Category.assoc (G.R (G.L X i) A), G.RL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Remove the inserted unit by the module right unitor. -/
def triangleRight (ρ : Right G i r) :
    middle G i X ≫ first G r ≫ r ≅ r :=
  post ((G.tensoringRight A).map₂Iso ρ) r (by
    change _ = G.R (insertR G i X ≫ r) A ≫ r
    rw [G.R_comp, Category.assoc]) (by
    change r = G.map (𝟙 X) (𝟙 A) ≫ r
    rw [G.map_id_id, Category.id_comp])

/-- Reassociate and then remove the inserted unit by the left algebra unitor. -/
def triangleLeft (b : Assoc G m r) (l : Pasting.Left G i m) :
    middle G i X ≫ first G r ≫ r ≅ r :=
  whiskerLeftIso (middle G i X) b ≪≫ post ((G.tensoringLeft X).map₂Iso l) r (by
    rw [← Category.assoc, middle_act]
    rfl) (by
    change r = G.map (𝟙 X) (𝟙 A) ≫ r
    rw [G.map_id_id, Category.id_comp])

end RightPasting

open RightPasting

namespace Algebra
variable {G} {A : B}

/-- A right action `r : X ⊗ A ⟶ X` with invertible reassociation and
unit 2-cells satisfying the module pentagon and triangle. -/
structure RightModule (S : Algebra G A) (X : B) where
  /-- The action. -/
  act : G.obj X A ⟶ X
  /-- Reassociate `(xa)b` to `x(ab)`. -/
  assoc : Assoc G S.mul act
  /-- Remove the unit acting on `x`. -/
  right : Right G S.one act
  /-- Coherence on `((xa)b)c`. -/
  pentagon : pentagonLong G S.mul act S.assoc assoc = pentagonShort G S.mul act assoc
  /-- Coherence on `(x1)a`. -/
  triangle : triangleRight G S.one act right = triangleLeft G S.mul S.one act assoc S.left

/-- Every algebra acts on itself by multiplication. -/
def regularRight (S : Algebra G A) : S.RightModule A where
  act := S.mul
  assoc := S.assoc
  right := S.right
  pentagon := S.pentagon
  triangle := S.triangle

end Algebra
end CatLib.TwoCategory.Gray
