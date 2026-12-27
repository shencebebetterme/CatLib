/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:39:29 +08:00
-/
import CatLib.FusionCategory.Grading.MarkedCrossedRealization

/-! Actual lift comparisons and their detection on the homogeneous components. -/

open CategoryTheory CatLib CatLib.CrossedBraiding CatLib.BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {H : Type (u+1)} [Group H] (e : G ≃* H)
    (X : BraidedCrossedExtension k G C) (nd : IsMugerNondegenerate C)

example : invertibleObstruction₃.{u+1,u} (X.classesAlong e) nd = 0 :=
  X.obstruction₃_eq_zero.{u+1,u,u} e nd

example {ρ : H →* BraidedAutEquivClass k C} (L : Discrete H ⥤ BraidedAut k C) [L.Monoidal]
    (d : ∀ h, BraidedAut.cls (L.obj (Discrete.mk h)) = ρ h) :
    X.RepresentsClass e (BraidedAut.liftClass d) ↔
      Nonempty (X.total.crossing.LiftCrossing X.inclusion
        (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) :=
  (X.representsClass_iff_comparison e d).trans
    (X.total.crossing.liftCrossingEquiv X.faithful).nonempty_congr

example {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal] (Y Z : LiftedExtension L) :
    Y.classOf = Z.classOf ↔
      ∃ J : CrossedEquivalence Y.extension.total.crossing Z.extension.total.crossing,
        ∃ i : Y.extension.inclusion ⋙ J.equiv.toFunctor ≅ Z.extension.inclusion,
          (letI := J.monoidal; i.hom.IsMonoidal) ∧
          Y.lift.Preserves Z.lift J.equiv.toModuleFunctor i :=
  LiftedExtension.classOf_eq_iff

example {ρ : H →* BraidedAutEquivClass k C} (x : LiftClasses ρ)
    {P : PicardMultiplication k G C} (p : LiftClasses.HasSectors nd e.toMonoidHom x P)
    {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    LiftClasses.sectorObstruction₄ nd e.toMonoidHom x = 0 ↔
      ∃ s, ∃ R : (P.homogeneousGrading a).FusionRealization s,
        ∃ (T : Discrete G ⥤ BraidedAut k C) (_ : T.Monoidal)
          (E : LiftedExtension T), R.HasTarget E.extension.total :=
  p.sectorObstruction₄_eq_zero_iff_associated h
