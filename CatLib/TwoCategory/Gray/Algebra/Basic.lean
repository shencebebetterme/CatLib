/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:53:42 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Tensor

/-! # Algebras and left modules in a Gray monoid

We use Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
Definitions 1.2.1 and 1.3.1 (https://arxiv.org/abs/2205.06453).
The associator is oriented from left to right. We share the pentagon
and triangle between an algebra and a module by allowing the last slot
to have type `X`. The short side of the pentagon explicitly exchanges
two disjoint contractions using the Gray interchanger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

namespace Pasting
variable {A X : B} (m : G.obj A A ⟶ A) (i : G.unit ⟶ A) (r : G.obj A X ⟶ X)

/-- Multiply the first pair of `(AA)X`. -/
abbrev first (X : B) := G.R m X

/-- Act in the last two slots of `(AA)X`. -/
abbrev last := G.α A A X ≫ G.L A r

/-- Insert the algebra unit before an input of type `X`. -/
abbrev insertL (X : B) := eqToHom (G.left_obj X).symm ≫ G.R i X

/-- Insert the algebra unit after an input of type `X`. -/
abbrev insertR (X : B) := eqToHom (G.right_obj X).symm ≫ G.L X i

/-- The associativity 2-cell, with common source object `(AA)X`. -/
abbrev Assoc := first G m X ≫ r ≅ last G r ≫ r

/-- The left unit 2-cell. -/
abbrev Left := insertL G i X ≫ r ≅ 𝟙 X

/-- The right unit 2-cell for multiplication. -/
abbrev Right := insertR G i A ≫ m ≅ 𝟙 A

/-- Contract slots 1 and 2 in `((AA)A)X`. -/
abbrev step₁ (X : B) := G.R (first G m A) X

/-- Contract slots 2 and 3 in `((AA)A)X`. -/
abbrev step₂ (X : B) := G.R (last G m) X

/-- Contract slots 3 and 4 in `((AA)A)X`. -/
abbrev step₃ := G.α (G.obj A A) A X ≫ G.L (G.obj A A) r

/-- Apply algebra associativity in the first three slots. -/
def outer (a : Assoc G m m) (X : B) :
    step₁ G m X ≫ first G m X ≅ step₂ G m X ≫ first G m X :=
  eqToIso (G.R_comp (first G m A) m X).symm ≪≫
    (G.tensoringRight X).map₂Iso a ≪≫ eqToIso (G.R_comp (last G m) m X)

/-- The common rebracketing before acting in the last three slots. -/
abbrev shift (A X : B) :=
  G.R (G.α A A A) X ≫ G.α A (G.obj A A) X

theorem middle_last :
    step₂ G m X ≫ last G r = shift G A X ≫ G.L A (first G m X ≫ r) := by
  unfold step₂ last shift first
  rw [G.R_comp, G.L_comp, Category.assoc, Category.assoc, ← Category.assoc (G.R (G.L A m) X),
    G.RL, Category.assoc]

theorem final_last :
    step₃ G r ≫ last G r = shift G A X ≫ G.L A (last G r ≫ r) := by
  unfold step₃ last shift
  rw [Category.assoc, ← Category.assoc (G.L _ _), G.LL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Apply module associativity in the final three slots. -/
def inner (a : Assoc G m r) : step₂ G m X ≫ last G r ≅ step₃ G r ≫ last G r :=
  pre (shift G A X) ((G.tensoringLeft A).map₂Iso a) (middle_last G m r) (final_last G r)

/-- Interchange of the first and last pair of contractions. -/
def disjoint : step₁ G m X ≫ last G r ≅ step₃ G r ≫ first G m X :=
  pre (G.α (G.obj A A) A X) (G.interchanger m r) (by
    unfold step₁ first last
    rw [← Category.assoc, G.RR, Category.assoc]) (by
    unfold step₃
    rw [Category.assoc])

/-- Three reassociations from `((ab)c)x` to `a(b(cx))`. -/
def pentagonLong (a : Assoc G m m) (b : Assoc G m r) :
    step₁ G m X ≫ first G m X ≫ r ≅ step₃ G r ≫ last G r ≫ r :=
  post (outer G m a X) r (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (step₂ G m X) b ≪≫
    post (inner G m r b) r (Category.assoc ..).symm (Category.assoc ..).symm

/-- Two reassociations, with the Gray interchange in between. -/
def pentagonShort (b : Assoc G m r) :
    step₁ G m X ≫ first G m X ≫ r ≅ step₃ G r ≫ last G r ≫ r :=
  whiskerLeftIso (step₁ G m X) b ≪≫
    post (disjoint G m r) r (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (step₃ G r) b

/-- Insert the unit in the middle of `AX`. -/
abbrev middle (X : B) := G.R (insertR G i A) X

theorem middle_act :
    middle G i X ≫ last G r = G.L A (insertL G i X ≫ r) := by
  unfold middle insertL insertR last
  rw [G.R_comp, Category.assoc, ← Category.assoc (G.R (G.L A i) X), G.RL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Remove the inserted unit by the algebra right unitor. -/
def triangleRight (ρ : Right G m i) :
    middle G i X ≫ first G m X ≫ r ≅ r :=
  post ((G.tensoringRight X).map₂Iso ρ) r (by
    change _ = G.R (insertR G i A ≫ m) X ≫ r
    rw [G.R_comp, Category.assoc]) (by
    change r = G.map (𝟙 A) (𝟙 X) ≫ r
    rw [G.map_id_id, Category.id_comp])

/-- Reassociate and then remove the inserted unit by the module unitor. -/
def triangleLeft (b : Assoc G m r) (l : Left G i r) :
    middle G i X ≫ first G m X ≫ r ≅ r :=
  whiskerLeftIso (middle G i X) b ≪≫ post ((G.tensoringLeft A).map₂Iso l) r (by
    rw [← Category.assoc, middle_act]
    rfl) (by
    change r = G.map (𝟙 A) (𝟙 X) ≫ r
    rw [G.map_id_id, Category.id_comp])

end Pasting

open Pasting

/-- A pseudomonoid on `A` with invertible associative and unital
constraints, subject to the pentagon and triangle. -/
structure Algebra (A : B) where
  /-- Product `A ⊗ A ⟶ A`. -/
  mul : G.obj A A ⟶ A
  /-- Unit `I ⟶ A`. -/
  one : G.unit ⟶ A
  /-- Reassociate `(ab)c` to `a(bc)`. -/
  assoc : Assoc G mul mul
  /-- Remove the left unit. -/
  left : Left G one mul
  /-- Remove the right unit. -/
  right : Right G mul one
  /-- The pentagon includes the disjoint interchange. -/
  pentagon : pentagonLong G mul mul assoc assoc = pentagonShort G mul mul assoc
  /-- The two ways of removing a middle unit coincide. -/
  triangle : triangleRight G mul one mul right = triangleLeft G mul one mul assoc left

namespace Algebra
variable {G} {A : B}

/-- A left action `r : A ⊗ X ⟶ X` with invertible reassociation and
unit 2-cells satisfying the module pentagon and triangle. -/
structure LeftModule (S : Algebra G A) (X : B) where
  /-- The action. -/
  act : G.obj A X ⟶ X
  /-- Reassociate `(ab)x` to `a(bx)`. -/
  assoc : Assoc G S.mul act
  /-- Remove the unit acting on `x`. -/
  left : Left G S.one act
  /-- Coherence on `((ab)c)x`. -/
  pentagon : pentagonLong G S.mul act S.assoc assoc = pentagonShort G S.mul act assoc
  /-- Coherence on `(a1)x`. -/
  triangle : triangleRight G S.mul S.one act S.right = triangleLeft G S.mul S.one act assoc left

/-- Every algebra acts on itself by multiplication. -/
def regular (S : Algebra G A) : S.LeftModule A where
  act := S.mul
  assoc := S.assoc
  left := S.left
  pentagon := S.pentagon
  triangle := S.triangle

end Algebra
end CatLib.TwoCategory.Gray
