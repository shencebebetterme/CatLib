/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:11:36 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.BackRadical
public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateFull
public import CatLib.TwoCategory.StateSum.Pivotal.TwistDefect

/-! # Douglas–Reutter, Remark 2.2.12

Trace equality detects the surface ribbon condition. The difference
between the cuts is given by an endomorphism on the object mate. Lift it
to the original strand by fullness and use nondegeneracy of the back
pairing to identify the lift with the identity. We work in `End(𝟙 I)`
throughout, so the tensor unit need not be simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {S : Surface G} (d : S.FoldAdjoints)
    (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] (lin : TensorLinear k G)

namespace FoldAdjoints

include k lin d

/-- Testing the two back cuts on all endomorphisms of a single strand
already forces twist cancellation on its mate. -/
theorem defect_eq_id {X Y : B} {f : X ⟶ Y}
    (h : ∀ u : f ⟶ f, S.backCap u = S.back u) : S.defect f = 𝟙 _ := by
  let : (S.sharp X Y).Full := objectMate_full k lin (S.positive X) (S.positive Y)
  obtain ⟨w,hw⟩ := (S.sharp X Y).map_surjective (S.defect f)
  have ew : w = 𝟙 f := by
    apply sub_eq_zero.mp
    change w - 𝟙 f ∈ (⊥ : Submodule k (f ⟶ f))
    rw [← S.backLinear_radical k lin f f]
    intro u
    rw [Preadditive.sub_comp, Category.id_comp, map_sub, sub_eq_zero,
      (S.backLinear k lin X Y).cyclic]
    exact (h _).symm.trans (d.backCap_defect hw u)
  rw [← hw, ew, CategoryTheory.Functor.map_id]

variable (c : S.MateCoherence)
include c

/-- Remark 2.2.12. The back cut identity of Proposition 2.2.9 is
equivalent to the surface ribbon condition. -/
theorem surfaceRibbon_iff_trace :
    d.SurfaceRibbon ↔ ∀ {X Y : B} {f : X ⟶ Y} (u : f ⟶ f), S.backCap u = S.back u := by
  refine ⟨fun r _ _ _ u => r.trace_eq c u, fun h => ?_⟩
  rw [d.surfaceRibbon_iff, c.ribbon_iff]
  intro X Y f
  exact (Ambi.twistDefect_eq_id _ _ _).mp (d.defect_eq_id k lin (f := f) h)

/-- With the opposite folds identified, it is equivalent to the pair of
circular cut identities, one for each orientation. -/
theorem surfaceRibbon_iff_circular (w : S.InvolutiveFolds) :
    d.SurfaceRibbon ↔ S.Circular :=
  ⟨fun r => r.circular c w, fun e =>
    (d.surfaceRibbon_iff_trace k lin c).mpr fun u => (e.back_eq u).symm⟩

/-- In each hom category it is enough to compare the two closed
identity coupons for the simple strands. -/
theorem surfaceRibbon_iff_simple :
    d.SurfaceRibbon ↔ ∀ {X Y : B} (f : X ⟶ Y) [Simple f],
      S.backCap (𝟙 f) = S.back (𝟙 f) := by
  refine ⟨fun r _ _ f _ => r.trace_eq c (𝟙 f), fun h => ?_⟩
  apply (d.surfaceRibbon_iff_trace k lin c).mpr
  intro X Y f u
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := lin.right_add
  let := lin.right_linear
  let q := pullTrace (S.planar.rightTrace k (G.obj X (S.dual Y)) G.unit)
    (rightCap (S.positive Y) X)
  exact trace_ext q (S.backLinear k lin X Y) (fun g _ => h g)
    (LocallyFiniteSemisimple.semisimple (k := k) f) u

/-- In characteristic zero, with nesting and opposite folds, the
prefusion finiteness assumptions let us compare all four cuts. The
forward direction uses automatic sphericality. -/
theorem surfaceRibbon_iff_fourClosures [CharZero k] [SimpleObject G.unit]
    (w : S.InvolutiveFolds) (n : S.Nested)
    (dec : HasSimpleDecompositions B) (fin : FiniteSimpleObjects B) :
    d.SurfaceRibbon ↔ S.FourClosures := by
  refine ⟨fun r => (r.traceData c w n).fourClosures k lin dec fin, fun h => ?_⟩
  apply (d.surfaceRibbon_iff_trace k lin c).mpr
  exact fun u => (h u).2.2.symm.trans (h u).1

end FoldAdjoints
end CatLib.TwoCategory.StateSum.Surface
