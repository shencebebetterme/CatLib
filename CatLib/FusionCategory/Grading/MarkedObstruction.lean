/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:24:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedLift
public import CatLib.FusionCategory.Grading.CrossedNeutralObstruction
public import CatLib.FusionCategory.Grading.PicardLiftedRealization

/-!
# Fourth obstruction for a marked crossed extension

For a fixed braided fusion category, a categorical action is realized
precisely when its fourth obstruction vanishes. The necessity proof
works on any charged presentation of the given marked extension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CrossedBraiding
open BraidedAutEquivClass LiftClasses FusionGrading
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {H : Type (u+1)} [Group H] (e : G ≃* H) (nd : IsMugerNondegenerate C)
    {ρ : H →* BraidedAutEquivClass k C}
    {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
    (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = ρ g)
    {X : ChargedExtension k G C} {E : BraidedCrossedExtension k G C}
local notation "J" => Discrete.monoidalFunctor e.toMonoidHom

/-- A presented marked extension has the sectors of the action, including
the identifications of all relative products. -/
theorem FusionGrading.ChargedExtension.Realizes.hasSectors
    (h : X.Realizes E) (z : LiftComparison E.inclusion ((J) ⋙ L)) :
    HasSectors nd e.toMonoidHom (BraidedAut.liftClass d) X.fixed.2.products :=
  X.positive.hasSectors_of_twist X.fixed.2.associator.property.1 e nd d
    E.associatedLift.braidedFunctor (fun _ _ t => (E.admits_lift_iff _).mp (h.liftComparison t))
      ((E.admits_lift_iff _).mp ⟨z⟩)

theorem BraidedCrossedExtension.sectorObstruction₄_eq_zero {x : LiftClasses ρ}
    (r : E.RepresentsClass e x) : sectorObstruction₄ nd e.toMonoidHom x = 0 := by
  obtain ⟨L,_,d,rfl,⟨z⟩⟩ := r
  obtain ⟨Y,h⟩ := ChargedExtension.exists_extract E
  exact (h.hasSectors e nd d z).coherent_iff.mp ⟨Y.fixed.2.associator⟩

/-- The obstruction detects existence on a prescribed base and at a
prescribed class of actions. -/
theorem BraidedAutEquivClass.LiftClasses.exists_representing_iff (x : LiftClasses ρ) :
    (∃ Y : BraidedCrossedExtension k G C, Y.RepresentsClass e x) ↔
      sectorObstruction₄ nd e.toMonoidHom x = 0 :=
  ⟨fun ⟨_,r⟩ => BraidedCrossedExtension.sectorObstruction₄_eq_zero e nd r,
    exists_representing e x⟩

/-- The action can also be specified by a representative functor. -/
theorem BraidedAutEquivClass.LiftClasses.nonempty_lifted_iff :
    Nonempty (LiftedExtension ((J) ⋙ L)) ↔
      sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClass d) = 0 :=
  ⟨fun ⟨W⟩ => BraidedCrossedExtension.sectorObstruction₄_eq_zero (E := W.extension) e nd
    ((W.extension.representsClass_iff_comparison e d).mpr ⟨W.lift⟩), exists_lifted⟩

/-- In particular, reindexing the obstruction does not require changing
the action functor on the grading group. -/
theorem BraidedAut.nonempty_liftedExtension_iff {σ : G →* BraidedAutEquivClass k C}
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (a : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = σ g) :
    Nonempty (LiftedExtension D) ↔ sectorObstruction₄ nd e.toMonoidHom (liftClassAlong e a) = 0 := by
  refine ⟨fun ⟨W⟩ => ?_, nonempty_liftedExtension e nd a⟩
  have q := (W.extension.admits_lift_iff _).mp ⟨W.lift⟩
  have h := (W.extension.admits_lift_iff _).mpr
    (q.trans (MonoidallyIsomorphic.discrete_cancel e D).symm)
  exact BraidedCrossedExtension.sectorObstruction₄_eq_zero e nd
    (E := W.extension) ⟨Discrete.monoidalFunctor e.symm.toMonoidHom ⋙ D,inferInstance,(fun g => a (e.symm g)),rfl,h⟩

end CatLib
