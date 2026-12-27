/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:22:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftPassage
public import CatLib.FusionCategory.Grading.RealizedMarking

/-!
# A prescribed lift on every realization

The central placement and the canonical marking agree. Consequently
a twist on the charged presentation induces a comparison on each
realization with its own marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.ChargedExtension
open CategoryTheory MonoidalCategory CrossedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {X : ChargedExtension k G B} {E : BraidedCrossedExtension k G B}
    {L : Discrete G ⥤ BraidedAut k B} [L.Monoidal]


/-- A chosen graded presentation identifies both the half-braiding
and the passages for the requested lift. -/
def RealizesLift (X : ChargedExtension k G B) (t : X.charge.Twist L) (Y : LiftedExtension L) : Prop :=
  ∃ r : X.fixed.2.system.Realization Y.extension.total.grading,
    ∃ i : X.fixed.2.neutralFunctor ⋙ r.functor ≅ Y.extension.inclusion,
      i.hom.IsMonoidal ∧ PreservesHalfBraiding r.functor i X.half Y.extension.markedHalf ∧
      r.PreservesLift (X := Y) i (X.fixed.2.associator.passages t)

theorem Realizes.exists_liftComparison (h : X.Realizes E) (t : X.charge.Twist L) :
    ∃ y : LiftComparison E.inclusion L, X.RealizesLift t ⟨E,y⟩ := by
  obtain ⟨r,i,hi,h⟩ := h
  let a := X.fixed.2.associator
  let b := X.charge
  let e := a.placementIso b
  let j := Functor.isoWhiskerRight e r.functor ≪≫ i
  let : j.hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerRight e.hom r.functor ≫ i.hom).IsMonoidal
  have q := E.sector_marking (a.central b) j
    (h.changeSource e (fun T => ((a.central b).obj T).2) (a.placement_crossing b))
  let c := r.sector_cover E
  let := r.ff.full
  let s := PicardMultiplication.CompatibleReassociation.sectorCrossings t a.property.1
    a.identityCorrection E.total.crossing X.positive r.functor c q
  refine ⟨(s.liftCrossing.toComparison E.faithful).changeMarking j,r,i,hi,h,?_⟩
  intro g m hm Z
  subst g
  exact (s.preservesPassage E.faithful j (m := m) rfl Z).of_changeSource
    (e := e) (i := i) (a.placement_pass t m Z)

theorem Realizes.liftComparison (h : X.Realizes E) (t : X.charge.Twist L) :
    Nonempty (LiftComparison E.inclusion L) := by
  exact ⟨(h.exists_liftComparison t).choose⟩

end CatLib.FusionGrading.ChargedExtension
