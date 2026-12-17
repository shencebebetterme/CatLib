/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:03:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.LeftObjectMate
public import CatLib.TwoCategory.StateSum.Pivotal.MateCoherence
public import CatLib.TwoCategory.StateSum.Pivotal.TwistEquivalence
public import CatLib.TwoCategory.StateSum.Pivotal.TraceEquality

/-! # The surface ribbon equation and equality of the two cuts

Douglas–Reutter, Definition 2.2.4 C8 and Proposition 2.2.9. We state
the equation as equality of two 2-cells `#f ⟶ f#`. Both use the fold
comparison `#f ≅ ((f*)#)*`, so it cancels. The two twist formulas use
the pair of adjunctions of the same strand in opposite orders.

The hypotheses use the identity and composition coherences of the
concrete object mate. These are given explicitly in `MateCoherence`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {S : Surface G} {X Y : B}

namespace MateCoherence
variable (c : S.MateCoherence)

/-- Transport both adjunctions of `f` across the object duality.
The reversed strand of `f#` is `(f*)#`. -/
def transport {f : X ⟶ Y} (a : Ambi f) : Ambi ((S.sharp X Y).obj f) where
  star := (S.sharp Y X).obj a.star
  out := ⟨S.cup a.flip, S.cap a, c.left_zigzag a, c.right_zigzag a.flip⟩
  back := ⟨S.cup a, S.cap a.flip, c.left_zigzag a.flip, c.right_zigzag a⟩

include c in
/-- Under compositional coherence the open cancellation law is
equivalent to the ribbon comparison in adjoint coordinates. -/
theorem ribbon_iff : S.Ribbon ↔ S.TwistCancellation := by
  refine ⟨fun t => t.cancel c.triangles, fun h X Y f => ?_⟩
  let a := c.transport (S.planar.dual f)
  exact (Ambi.ribbon_iff _ _ a.out a.back).mpr (h f)

end MateCoherence

namespace FoldAdjoints

variable (d : S.FoldAdjoints)

/-- Right-over twist. Insert the unit for `f*` after bending, then
evaluate against the planar cap at `(f*)#`. -/
def overTwist (f : X ⟶ Y) : (S.leftSharp X Y).obj f ⟶ (S.sharp X Y).obj f :=
  (d.leftSharp_iso f).hom ≫
    (S.planar.dual ((S.sharp Y X).obj (S.planar.dual f).star)).over
      (S.cup (S.planar.dual f).flip)

/-- Left-under twist. Turn the opposite crossing over by the planar
mate correspondence. -/
def underTwist (f : X ⟶ Y) : (S.leftSharp X Y).obj f ⟶ (S.sharp X Y).obj f :=
  let a := S.planar.dual ((S.sharp X Y).obj f)
  let b := S.planar.dual ((S.sharp Y X).obj (S.planar.dual f).star)
  (d.leftSharp_iso f).hom ≫
    (conjugateEquiv a.out b.back).symm (a.over (S.cup (S.planar.dual f)))

/-- Surface ribbon equation in the two actual mate spaces. -/
def SurfaceRibbon : Prop :=
  ∀ {X Y : B} (f : X ⟶ Y), d.overTwist f = d.underTwist f

/-- Cancelling the common fold comparison gives precisely the
ribbon law on adjoints. -/
theorem surfaceRibbon_iff : d.SurfaceRibbon ↔ S.Ribbon := by
  unfold SurfaceRibbon overTwist underTwist Ribbon Ambi.Ribbon
  simp only [cancel_epi, Equiv.eq_symm_apply]
  exact ⟨fun h _ _ f => (h f).symm, fun h _ _ f => (h f).symm⟩

end FoldAdjoints

variable {d : S.FoldAdjoints} (r : d.SurfaceRibbon) (c : S.MateCoherence)
include r c

/-- Douglas–Reutter, Proposition 2.2.9. For any endomorphism of any
strand, closing on the target cap and on the source cup agree. -/
theorem FoldAdjoints.SurfaceRibbon.trace_eq {f : X ⟶ Y} (u : f ⟶ f) :
    S.backCap u = S.back u :=
  Ribbon.back_eq (d.surfaceRibbon_iff.mp r) c.triangles d u

/-- Object involutivity also gives the front comparison. -/
theorem FoldAdjoints.SurfaceRibbon.circular (w : S.InvolutiveFolds) : S.Circular :=
  Ribbon.circular (d.surfaceRibbon_iff.mp r) c.triangles d w

/-- Nested folds together with the open ribbon equation give all
inputs of the automatic sphericality theorem. -/
def FoldAdjoints.SurfaceRibbon.traceData (w : S.InvolutiveFolds)
    (n : S.Nested) : S.PivotalTraceData :=
  Ribbon.traceData (d.surfaceRibbon_iff.mp r) c.triangles d w n

end CatLib.TwoCategory.StateSum.Surface
