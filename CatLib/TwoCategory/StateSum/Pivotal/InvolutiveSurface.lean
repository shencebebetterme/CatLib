/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:48:21 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.OppositeNesting
public import CatLib.TwoCategory.Gray.Spherical.Properties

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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open StateSum TensorActions
variable {P : G.actions.PlanarPivotal} (S : Pivotal P) {X Y : B} {f : X ⟶ Y}

/-- The same folds and cusps, now on the cubical tensor. -/
def strictRightDuals : RightDuals G where
  planar := Planar.ofStrict P.toPlanarPivotal
  compatible := Planar.ofStrictCompatible P.toPlanarPivotal
  left := Planar.ofStrictLeft P
  right := Planar.ofStrictRight P
  dual := S.dualObj
  positive X := ⟨S.ev X, S.coev X, S.cuspC X, S.cuspD X⟩
  twice := S.dualObj_dualObj

def ofStrict : Surface G := (strictRightDuals S).surface

theorem ofStrict_frontCap (u : f ⟶ f) :
    (ofStrict S).frontCap u = S.frontTrace u :=
  Planar.ofStrict_right P.toPlanarPivotal _

theorem ofStrict_backCap (u : f ⟶ f) :
    (ofStrict S).backCap u = S.backTrace u :=
  Planar.ofStrict_right P.toPlanarPivotal _

/-- The C5 comparison uses the coevaluation at the dual object. -/
def strictAdjointFolds : (strictRightDuals S).AdjointFolds :=
  fun A => eqToIso (S.dual_ev A)

/-- The tensor formula for evaluation gives the nested cap. -/
def strictNested : (ofStrict S).PositiveNested where
  dual_tensor := S.dualObj_tensorObj
  positive A X := by
    refine eqToIso ?_
    change S.ev (G.obj A X) =
      eqToHom (congrArg (G.obj (G.obj A X)) (S.dualObj_tensorObj A X)) ≫
      eqToHom (G.assoc_obj (G.obj A X) (S.dualObj X) (S.dualObj A)).symm ≫
      G.R (contractRight A (S.ev X)) (S.dualObj A) ≫ S.ev A
    have he : G.R (eqToHom (G.right_obj A)) (S.dualObj A) =
        G.α A G.unit (S.dualObj A) ≫
          eqToHom (congrArg (G.obj A) (G.left_obj (S.dualObj A))) := by
      rw [G.R_eq, MonoidStructure.α, eqToHom_trans]
    refine (S.ev_tensorObj A X).trans ?_
    simp only [contractRight, G.R_comp, he, Category.assoc]
    rw [← Category.assoc (G.R (G.L _ _) _), G.RL]
    simp only [MonoidStructure.α, G.R_eq, Category.assoc, eqToHom_trans_assoc]
    rfl

end StateSum.Surface
end CatLib.TwoCategory
