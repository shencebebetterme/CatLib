/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:49:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FourthCoefficients
public import CatLib.FusionCategory.Grading.PicardExtensionCriterion
public import CatLib.FusionCategory.Grading.LiftedReindex
public import CatLib.FusionCategory.Grading.LiftedTwist

/-! # Fixed lifts over a group of larger labels

The universe of a finite grading group can exceed that of the base
field. The classes below are those of extensions graded by the original
group. Only the computation by balanced products uses a small group.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut

open CategoryTheory MonoidalSimplex
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type u} [Group G] {H : Type (max u v)} [Group H]
    (nd : IsMugerNondegenerate C)
    (L : Discrete H ⥤ BraidedAut k C) [L.Monoidal]

local notation "H³" => scalarCohomologyULift H kˣ 3
local notation "H⁴" => scalarCohomologyULift H kˣ 4
local notation "κ" => fourthKInvariant k C nd

/-- The obstruction detected on any small model is the restriction of
the same class on the given group. -/
theorem isFourthObstruction_reindex_iff (e : G ≃* H) (x : H⁴) :
    IsFourthObstruction nd (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)
      (scalarULiftEquiv kˣ e 4 x) ↔ x = fourthPullbackULift L κ := by
  rw [isFourthObstruction_iff, ← scalarULiftEquiv_fourthPullback]
  exact (scalarULiftEquiv kˣ e 4).injective.eq_iff

variable [Finite H]

/-- Compute the obstruction from sectors of a small presentation of L.
The outer universe of the result is the universe of H. -/
def fourthObstructionULift : H⁴ :=
  let e : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let D := Discrete.monoidalFunctor e.toMonoidHom ⋙ L
  let i : Shrink.{u} H ≃* ULift.{u+1} (Shrink.{u} H) := MulEquiv.ulift.symm
  (scalarULiftEquiv kˣ e 4).symm
    (-BraidedAutEquivClass.LiftClasses.sectorObstruction₄ nd i.toMonoidHom
      (liftClassAlong i (cls_classHom D)))

/-- The sector definition computes the pullback of the universal class
on the group of the original lift. -/
theorem fourthObstructionULift_eq_pullback :
    fourthObstructionULift nd L = fourthPullbackULift L κ := by
  let e : Shrink.{u} H ≃* H := Shrink.mulEquiv
  apply (scalarULiftEquiv kˣ e 4).injective
  rw [scalarULiftEquiv_fourthPullback]
  unfold fourthObstructionULift
  dsimp only
  rw [AddEquiv.apply_symm_apply, short_sectorObstruction₄_eq_pullback]

/-- Every small presentation detects exactly the same obstruction. -/
theorem isFourthObstruction_iff_eq_ulift (e : G ≃* H) (x : H⁴) :
    IsFourthObstruction nd (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)
      (scalarULiftEquiv kˣ e 4 x) ↔ x = fourthObstructionULift nd L := by
  rw [fourthObstructionULift_eq_pullback, isFourthObstruction_reindex_iff]

/-- Restricting a lift along a homomorphism restricts its sector class. -/
theorem fourthObstructionULift_precomp {J : Type (max u v)} [Group J] [Finite J]
    (f : J →* H) :
    fourthObstructionULift nd (Discrete.monoidalFunctor f ⋙ L) =
      scalarPullback (ULift.{max u v} kˣ) f 4 (fourthObstructionULift nd L) := by
  rw [fourthObstructionULift_eq_pullback, fourthObstructionULift_eq_pullback]
  exact fourthPullback_precomp L f _

/-- Vanishing of the fourth pullback on the actual group, without making
a choice of small model part of the statement. -/
theorem nonempty_liftedExtension_iff_fourthPullbackULift :
    Nonempty (LiftedExtension L) ↔ fourthPullbackULift L κ = 0 := by
  let e : Shrink.{u} H ≃* H := Shrink.mulEquiv
  let : Finite (Shrink.{u} H) := Finite.of_equiv H e.symm.toEquiv
  rw [← LiftedExtension.nonempty_reindex_iff L e, nonempty_liftedExtension_iff_fourthKInvariant nd,
    ← scalarULiftEquiv_fourthPullback]
  exact map_eq_zero_iff _ (scalarULiftEquiv kˣ e 4).injective

/-- Translation on the original classes can be tested by cocycle twisting
on a small presentation. The reindexing equivalence retains the lift. -/
theorem liftedExtension_torsor_reindex [Finite G] (e : G ≃* H)
    (h : fourthPullbackULift L κ = 0) :
    ∃ T : AddTorsor H³ (LiftedExtension.Classes L), ∀ (ξ : H³) (E F : LiftedExtension L),
      T.vadd ξ E.classOf = F.classOf ↔
        LiftedExtension.IsTwist (scalarULiftEquiv kˣ e 3 ξ) (E.reindex e) (F.reindex e) := by
  have b := (nonempty_liftedExtension_iff_fourthPullbackULift nd L).mpr h
  obtain ⟨t,w⟩ := LiftedExtension.exists_torsor nd
    ((LiftedExtension.nonempty_reindex_iff L e).mpr b)
  refine ⟨pullbackAddTorsorOfEquiv (scalarULiftEquiv kˣ e 3) (LiftedExtension.reindexEquiv L e) t,
    fun ξ E F => ?_⟩
  rw [pullbackAddTorsorOfEquiv_vadd_iff, LiftedExtension.reindexEquiv_apply,
    LiftedExtension.reindexEquiv_apply]
  exact w _ _ _

end CatLib.BraidedAut
