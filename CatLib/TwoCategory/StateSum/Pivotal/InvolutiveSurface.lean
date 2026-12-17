/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:48:21 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.OppositeNesting

/-! # Surfaces from involutive right duals

In Douglas–Reutter, Definition 2.2.4, one chooses a right dual for each
object. The negative fold at `X` is then the positive fold at `X#`, with
the sheet labelled `X##` identified with `X` by C7. This construction
exhibits the choices and comparisons required by `Surface`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Gray
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

/-- Relabel the right dual sheet of a dual pair by an object equality.
The cap and cup carry the two opposite transports. -/
def Gray.MonoidStructure.DualPair.transportRight {X D E : B} (a : G.DualPair X D)
    (p : D = E) : G.DualPair X E where
  ev := eqToHom (congrArg (G.obj X) p.symm) ≫ a.ev
  coev := a.coev ≫ eqToHom (congrArg (fun Z => G.obj Z X) p)
  zigIso := by
    subst E
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using a.zigIso
  zagIso := by
    subst E
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using a.zagIso

namespace StateSum.Surface

/-- Planar data and a single family of object dual pairs, with the
object involutivity law of Douglas–Reutter C7. -/
structure RightDuals (G : MonoidStructure B) where
  planar : Planar B
  compatible : Compatible planar
  left (X : B) : Preserves planar (leftTensor G X)
  right (X : B) : Preserves planar (rightTensor G X)
  dual : B → B
  positive (X : B) : G.DualPair X (dual X)
  twice : Function.Involutive dual

namespace RightDuals
variable (d : RightDuals G)

/-- The positive dual pair at the dual object supplies the negative pair. -/
def surface : Surface G where
  planar := d.planar
  compatible := d.compatible
  left := d.left
  right := d.right
  dual := d.dual
  positive := d.positive
  negative X := (d.positive (d.dual X)).transportRight (d.twice X)

/-- Transporting the negative cap at the dual object recovers the
original positive cap. -/
def involutiveFolds : d.surface.InvolutiveFolds where
  twice := d.twice
  evaluation X := by
    refine eqToIso ?_
    change eqToHom _ ≫ (d.surface.positive (d.dual (d.dual X))).ev = _
    rw [positive_transport (d.twice X)]
    exact eqToHom_trans_assoc _ _ _

/-- C5 for the chosen right duals, with the second dual renamed by C7. -/
abbrev AdjointFolds :=
  ∀ X : B, (d.planar.dual (d.positive X).ev).star ≅
    (d.positive (d.dual X)).coev ≫ eqToHom (congrArg (fun Z => G.obj Z (d.dual X)) (d.twice X))

/-- The transported cup in C5 is precisely the negative coevaluation. -/
def positiveStar (p : d.AdjointFolds) (X : B) :
    (d.surface.planar.dual (d.surface.positive X).ev).star ≅ (d.surface.negative X).coev :=
  p X

end RightDuals
end StateSum.Surface
end CatLib.TwoCategory
