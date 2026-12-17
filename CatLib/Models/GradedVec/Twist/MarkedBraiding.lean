/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:07:45 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PicardDouble

/-! # Braided autoequivalences in specified homogeneous coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
universe u v
variable {G H k : Type u} [CommGroup G] [CommGroup H] [Field k]
  [IsAlgClosed k] [Finite G]
local notation "L" => GradedVec.line k

omit [IsAlgClosed k] in
theorem equivalenceOfIsometry_line (a : cocycles G kˣ) (b : cocycles H kˣ)
    (e : G ≃* H) (t : ∀ x, a.val.2 x x = b.val.2 (e x) (e x)) (x : G) :
    Nonempty ((equivalenceOfIsometry a b e t).equiv.functor.obj (L x) ≅ L (e x)) := by
  let R := regrade e (assoc b)
  exact ⟨R.inverse.mapIso (regradeLine e (assoc b) x).symm ≪≫ R.unitIso.symm.app (L (e x))⟩

variable {C : Type v} [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C]
  {q : G → kˣ} {X : G → C}

/-- A graded model with prescribed simple representatives and scalar self-crossings. -/
structure Marking (q : G → kˣ) (X : G → C) where
  a : cocycles G kˣ
  diag (x : G) : a.val.2 x x = q x
  E : LinearBraidedEquivalence k (Vec a) C
  lines (x : G) : Nonempty (E.equiv.functor.obj (GradedVec.line k x) ≅ X x)

namespace Marking
variable (M : Marking q X)

omit [IsAlgClosed k] [Finite G] in
include M in
theorem cover (Y : C) (h : Simple Y) : ∃ x, Nonempty (X x ≅ Y) := by
  have s := simple_obj M.E.equiv.inverse Y
  obtain ⟨x,⟨i⟩⟩ := @GradedVec.line_iso_simple k _ G (M.E.equiv.inverse.obj Y) s
  exact ⟨x,⟨(M.lines x).some.symm ≪≫ M.E.equiv.functor.mapIso i ≪≫ M.E.equiv.counitIso.app Y⟩⟩

omit [IsAlgClosed k] [Finite G] in
include M in
theorem unique {x y : G} (i : X x ≅ X y) : x = y :=
  (simpleClassEquiv k (G := G)).injective (SimpleClass.of_eq_iff.mpr
    ⟨M.E.equiv.functor.preimageIso ((M.lines x).some ≪≫ i ≪≫ (M.lines y).some.symm)⟩)

def onLabels (F : LinearBraidedEquivalence k C C) : PointedPicard.orthogonal q := by
  let T := (M.E.trans F).trans M.E.symm
  let e := gradingGroupOfEquivalence M.a.val.1 (assoc M.a) (assoc M.a) T.equiv
  refine ⟨e,fun x => ?_⟩
  rw [← M.diag,← M.diag]
  exact (diagonal_of_line_iso M.a M.a T.equiv.functor x (e x)
    (maps_line_to_gradingGroupOfEquivalence (assoc M.a) (assoc M.a) T.equiv x).some).symm

omit [IsAlgClosed k] [Finite G] in
theorem onLabels_iso (F : LinearBraidedEquivalence k C C) (x : G) :
    Nonempty (F.equiv.functor.obj (X x) ≅ X ((M.onLabels F).val x)) := by
  let T := (M.E.trans F).trans M.E.symm
  obtain ⟨i⟩ := maps_line_to_gradingGroupOfEquivalence (assoc M.a) (assoc M.a) T.equiv x
  exact ⟨F.equiv.functor.mapIso (M.lines x).some.symm ≪≫ M.E.equiv.counitIso.symm.app _ ≪≫
    M.E.equiv.functor.mapIso i ≪≫ (M.lines _).some⟩

omit [Finite G] in
theorem onLabels_eq (F T : LinearBraidedEquivalence k C C) :
    M.onLabels F = M.onLabels T ↔ F.Isomorphic T := by
  constructor
  · intro h
    apply exists_monoidalIso_of_braided_simpleIso k
    intro i
    obtain ⟨x,⟨e⟩⟩ := M.cover i.rep i.simple_rep
    have t := M.onLabels_iso F x
    rw [h] at t
    exact ⟨F.equiv.functor.mapIso e.symm ≪≫ t.some ≪≫ (M.onLabels_iso T x).some.symm ≪≫
      T.equiv.functor.mapIso e⟩
  · rintro ⟨e,_⟩
    exact Subtype.ext (MulEquiv.ext fun x => M.unique
      ((M.onLabels_iso F x).some.symm ≪≫ e.app (X x) ≪≫ (M.onLabels_iso T x).some))

omit [IsAlgClosed k] in
theorem onLabels_surjective : Function.Surjective M.onLabels := by
  intro p
  have t (x : G) : M.a.val.2 x x = M.a.val.2 (p.val x) (p.val x) := by
    rw [M.diag,M.diag,p.property]
  let T := equivalenceOfIsometry M.a M.a p.val t
  let F := (M.E.symm.trans T).trans M.E
  refine ⟨F,Subtype.ext (MulEquiv.ext fun x => M.unique ?_)⟩
  let i := M.E.equiv.inverse.mapIso (M.lines x).some.symm ≪≫ M.E.equiv.unitIso.symm.app (L x)
  exact (M.onLabels_iso F x).some.symm ≪≫ M.E.equiv.functor.mapIso
    (T.equiv.functor.mapIso i ≪≫ (equivalenceOfIsometry_line M.a M.a p.val t x).some) ≪≫
    (M.lines _).some

/-- The orthogonal group is the group of actual linear braided autoequivalences
modulo monoidal natural isomorphism, in the given coordinates. -/
def autEquiv : BraidedAutEquivClass k C ≃* PointedPicard.orthogonal q := by
  let f : BraidedAutEquivClass k C → PointedPicard.orthogonal q :=
    Quotient.lift M.onLabels (fun F T => (M.onLabels_eq F T).mpr)
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨F⟩ ⟨T⟩ h
      exact Quotient.sound ((M.onLabels_eq F T).mp h)
    · intro p
      obtain ⟨F,rfl⟩ := M.onLabels_surjective p
      exact ⟨BraidedAutEquivClass.of F,rfl⟩
  refine MulEquiv.mk' (Equiv.ofBijective f b) ?_
  rintro ⟨F⟩ ⟨T⟩
  change M.onLabels (T.trans F) = M.onLabels F * M.onLabels T
  exact Subtype.ext (MulEquiv.ext fun x => M.unique ((M.onLabels_iso (T.trans F) x).some.symm ≪≫
    F.equiv.functor.mapIso (M.onLabels_iso T x).some ≪≫ (M.onLabels_iso F _).some))

theorem autEquiv_iso (F : LinearBraidedEquivalence k C C) (x : G) :
    Nonempty (F.equiv.functor.obj (X x) ≅ X ((M.autEquiv (BraidedAutEquivClass.of F)).val x)) :=
  M.onLabels_iso F x

end Marking
end CatLib.AbelianThreeCocycle
