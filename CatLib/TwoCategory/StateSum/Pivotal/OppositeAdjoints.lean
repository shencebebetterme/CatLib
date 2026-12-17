/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:45:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.FoldScalar
public import CatLib.TwoCategory.StateSum.Pivotal.ReverseCap

/-! # Adjoint folds in the opposite orientation

The two cusps of a dual pair determine the cup up to isomorphism once
the cap is fixed. Thus under object involutivity, the adjoint law for
the positive fold at the dual object gives the law for the negative
fold at the original object (Douglas–Reutter, Definition 2.2.4 C5, C7).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y D : B}

/-- Compare cups by unfolding one with the other cap, straightening
with the first cusp, and bending back with the second cusp. -/
def coevIsoOfEvIso (d e : G.DualPair X D) (i : d.ev ≅ e.ev) :
    d.coev ≅ e.coev := by
  let j : (unfoldBend d X).obj e.coev ≅ 𝟙 X :=
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso ((rightTensor G X).map₂Iso i) _))) ≪≫ e.zigIso
  exact (ρ_ d.coev).symm ≪≫ whiskerLeftIso _ ((leftTensor G D).mapId X).symm ≪≫
    (bend d X).mapIso j.symm ≪≫ bend_unfold d e.coev

/-- A cap comparison after transport identifies the coevaluations
after transport in the reverse direction. -/
def coevIsoOfEvTransport (d : G.DualPair X D) (e : G.DualPair Y D) (p : X = Y)
    (i : d.ev ≅ eqToHom (congrArg (fun Z => G.obj Z D) p) ≫ e.ev) :
    d.coev ≫ eqToHom (congrArg (G.obj D) p) ≅ e.coev := by
  subst Y
  exact ρ_ d.coev ≪≫ coevIsoOfEvIso d e (i ≪≫ λ_ e.ev)

/-- Taking the adjoint moves a transport at the source to the target. -/
def Planar.starOfIsoTransport (P : Planar B) (p : X = Y) {f : X ⟶ D} {g : Y ⟶ D}
    (i : f ≅ eqToHom p ≫ g) :
    (P.dual f).star ≅ (P.dual g).star ≫ eqToHom p.symm := by
  subst Y
  exact conjugateIsoEquiv (P.dual f).out (P.dual g).out (i ≪≫ λ_ g).symm ≪≫
    (ρ_ (P.dual g).star).symm

namespace Surface.InvolutiveFolds
variable {S : Surface G} (w : S.InvolutiveFolds)

/-- Involutivity identifies the cups as well as the caps. -/
def coevaluation (X : B) :
    (S.negative (S.dual X)).coev ≫ eqToHom (congrArg (G.obj (S.dual X)) (w.twice X)) ≅
      (S.positive X).coev :=
  coevIsoOfEvTransport _ _ (w.twice X) (w.evaluation X)

/-- The adjoint comparison at the dual object supplies the other
orientation, so one family of comparisons suffices for C5. -/
def foldAdjoints (p : ∀ X : B, (S.planar.dual (S.positive X).ev).star ≅
    (S.negative X).coev) : S.FoldAdjoints where
  positive := p
  negative X :=
    S.planar.starOfIsoTransport _ (w.opposite X) ≪≫
    whiskerRightIso (p (S.dual X)) _ ≪≫ w.coevaluation X

end Surface.InvolutiveFolds
end CatLib.TwoCategory.StateSum
