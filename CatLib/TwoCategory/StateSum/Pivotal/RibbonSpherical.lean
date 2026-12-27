/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:49:32 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.InvolutiveSurface
public import CatLib.TwoCategory.StateSum.Pivotal.OppositeAdjoints
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonConverse

/-! # Automatic sphericality from the open ribbon equation

Douglas–Reutter, Definition 2.2.4 and Proposition 2.2.9, and
[Chen, Theorem B](https://hexagonmath.org/pdf/2612.01769v1).

Start with the positive tensor and adjoint comparisons. Involutivity
supplies the opposite comparisons. The open ribbon equation and coherence
of the object mate give the two cut identities. Only the last step, passing
from these identities to sphericality, needs the prefusion hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Gray StateSum

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {S : Surface G}

namespace StateSum.Surface

/-- The open pivotal laws used by automatic sphericality. The tensor law
is the evaluation part of C2–C3. The adjoint comparison is C5. We use
the unit and composition laws for the object mate and C8 in adjoint
coordinates. No equality of closed traces is a field. -/
structure PivotalData (S : Surface G) where
  involutive : S.InvolutiveFolds
  nested : S.PositiveNested
  adjoint (X : B) : (S.planar.dual (S.positive X).ev).star ≅ (S.negative X).coev
  mates : S.MateCoherence
  ribbon : S.Ribbon

/-- With one choice of right dual per object, the negative dual pair and
the evaluation comparison in involutivity are canonical. -/
def RightDuals.pivotalData (d : RightDuals G) (n : d.surface.PositiveNested)
    (a : d.AdjointFolds) (m : d.surface.MateCoherence) (r : d.surface.Ribbon) :
    d.surface.PivotalData :=
  ⟨d.involutiveFolds, n, d.positiveStar a, m, r⟩

namespace PivotalData
variable (p : S.PivotalData)

/-- The two adjoint comparisons obtained from the positive folds. -/
def folds : S.FoldAdjoints := p.involutive.foldAdjoints p.adjoint

include p in
/-- The two twists agree as open maps between the actual object mates. -/
theorem surfaceRibbon : p.folds.SurfaceRibbon :=
  p.folds.surfaceRibbon_iff.mpr p.ribbon

/-- Proposition 2.2.9 supplies the circularity component for both
orientations. Involutivity gives the negative tensor law. -/
def traceData : S.PivotalTraceData :=
  FoldAdjoints.SurfaceRibbon.traceData p.surfaceRibbon p.mates p.involutive
    (p.nested.toNested p.involutive)

end PivotalData
end StateSum.Surface

namespace Gray.IsPrefusion

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  (h : IsPrefusion k G)
include h

/-- In characteristic zero a pivotal prefusion surface is spherical. -/
theorem spherical_of_pivotal (p : S.PivotalData) : S.Spherical :=
  h.spherical p.traceData

/-- Change both the side and the cut of an arbitrary coupon. -/
theorem fourClosures_of_pivotal (p : S.PivotalData) : S.FourClosures :=
  h.fourClosures p.traceData

/-- With coherent object mates and involutive, nested folds, it suffices
to test just the two back cuts on simple identity coupons. This recovers
the ribbon law, hence agreement in both orientations on every coupon. -/
theorem fourClosures_iff_simple_back (m : S.MateCoherence) (w : S.InvolutiveFolds)
    (n : S.PositiveNested)
    (a : ∀ X : B, (S.planar.dual (S.positive X).ev).star ≅ (S.negative X).coev) :
    S.FourClosures ↔ ∀ {X Y : B} (f : X ⟶ Y) [Simple f],
      S.backCap (𝟙 f) = S.back (𝟙 f) := by
  let := h.finite.toLocallyFiniteSemisimple
  let := h.simple
  let d := w.foldAdjoints a
  exact (d.surfaceRibbon_iff_fourClosures k h.linear m w (n.toNested w)
    h.finite.decomposition h.finite.finiteSimples).symm.trans
      (d.surfaceRibbon_iff_simple k h.linear m)

end Gray.IsPrefusion

namespace StateSum.Surface
open TensorActions
variable {P : G.actions.PlanarPivotal} (V : Pivotal P)

theorem isSpherical_iff :
    V.IsSpherical ↔ ∀ (X : B) (u : 𝟙 X ⟶ 𝟙 X),
      (ofStrict V).frontCap u = (ofStrict V).backCap u := by
  constructor
  · intro h X u
    exact (ofStrict_frontCap V u).trans ((h X u).trans (ofStrict_backCap V u).symm)
  · intro h X u
    exact (ofStrict_frontCap V u).symm.trans ((h X u).trans (ofStrict_backCap V u))

theorem isSpherical_of_fourClosures (h : (ofStrict V).FourClosures) : V.IsSpherical :=
  (isSpherical_iff V).mpr fun _ u => (h u).2.1.symm.trans (h u).2.2

/-- Supply only the open mate and ribbon identities when proving sphericality
by CatLib's characteristic-zero theorem. -/
def strictPivotalData (m : (ofStrict V).MateCoherence) (r : (ofStrict V).Ribbon) :
    (ofStrict V).PivotalData :=
  (strictRightDuals V).pivotalData (strictNested V) (strictAdjointFolds V) m r

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] (h : Gray.IsPrefusion k G)

include h in
theorem isSpherical_of_mates (m : (ofStrict V).MateCoherence) (r : (ofStrict V).Ribbon) :
    V.IsSpherical :=
  isSpherical_of_fourClosures V (h.fourClosures_of_pivotal (strictPivotalData V m r))

end StateSum.Surface

end CatLib.TwoCategory
