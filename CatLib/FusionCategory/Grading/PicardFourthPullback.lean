/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:14:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardFourthInvariant
public import CatLib.FusionCategory.Grading.PicardNervePullback
public import CatLib.FusionCategory.Grading.PicardNerveSectors
public import CatLib.FusionCategory.Grading.MarkedObstruction

/-! # The fourth obstruction as a universal pullback
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open BraidedAutEquivClass LiftClasses MonoidalSimplex PicardModule

variable {G : Type u} [Group G] {H : Type (u+1)} [Group H]
    (e : G ≃* H) (nd : IsMugerNondegenerate C)

/-- The obstruction of a lift restricted along an arbitrary homomorphism.
The nerve and all its sector representatives are independent of both groups. -/
theorem sectorObstruction₄_eq_restricted (ι : G →* H) {ρ : H →* BraidedAutEquivClass k C}
    {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
    (d : ∀ g, cls (L.obj (Discrete.mk g)) = ρ g) :
    sectorObstruction₄ nd ι (liftClass d) =
      fourthPullback (Discrete.monoidalFunctor ι ⋙ L) (fourthInvariant k C nd) := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let E := boundaryEquivalence k C nd
  let := E.inverseMonoidal
  let R := Discrete.monoidalFunctor ι ⋙ L
  let P := normalizedFrame k C nd
  let u : P.piece (R.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C :=
    nerveProducts_one nd E.inverse R
  have h : HasSectors nd ι (liftClass d) (P.multiplication R u) := by
    refine (hasSectors_iff nd ι d _).mpr ⟨L ⋙ E.inverse,inferInstance,?_,?_⟩
    · exact (MonoidallyIsomorphic.assoc L E.inverse E.functor).trans
        (((MonoidallyIsomorphic.counit E).whiskerLeft L).trans (MonoidallyIsomorphic.rightUnitor L))
    · exact isSectorMultiplication_nerve nd E.inverse L ι
  exact ((exists_sectors nd ι (liftClass d)).choose_spec.obstruction₄_congr h).trans
    ((picardSection k C nd).obstruction₄_eq_pullback R u h.hasReassociation)

variable {σ : G →* BraidedAutEquivClass k C}
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (d : ∀ g, cls (D.obj (Discrete.mk g)) = σ g)

/-- For an actual categorical lift the sector obstruction is exactly
the pullback of the fourth invariant. The auxiliary change of universe
cancels already at the level of simplices. -/
theorem sectorObstruction₄_eq_pullback :
    sectorObstruction₄ nd e.toMonoidHom (liftClassAlong e d) =
      fourthPullback D (fourthInvariant k C nd) := by
  unfold liftClassAlong
  rw [sectorObstruction₄_eq_restricted, fourthPullback_cancel]

section
variable (D)

/-- The outer action underlying a categorical action. -/
def classHom : G →* BraidedAutEquivClass k C :=
  MonoidHom.mk' (fun g => cls (D.obj (Discrete.mk g))) (fun a b =>
    ((nonempty_hom_iff _ _).mp ⟨μ D (Discrete.mk a) (Discrete.mk b)⟩).symm.trans
      (cls_tensor _ _))

omit [IsAlgClosed k] [CharZero k] in
theorem cls_classHom (g : G) : cls (D.obj (Discrete.mk g)) = classHom D g := rfl

end

/-- Existence for a specified lift, with the obstruction expressed on
the automorphism nerve. -/
theorem nonempty_liftedExtension_iff_pullback [Finite G] (D : Discrete G ⥤ BraidedAut k C)
    [D.Monoidal] :
    Nonempty (LiftedExtension D) ↔ fourthPullback D (fourthInvariant k C nd) = 0 := by
  let e : G ≃* ULift.{u+1} G := MulEquiv.ulift.symm
  rw [nonempty_liftedExtension_iff e nd (cls_classHom D), sectorObstruction₄_eq_pullback]

/-- With the transgression convention, the short-over-long obstruction
is the pullback of the fourth k-invariant. -/
theorem short_sectorObstruction₄_eq_pullback :
    -sectorObstruction₄ nd e.toMonoidHom (liftClassAlong e d) =
      fourthPullback D (fourthKInvariant k C nd) := by
  rw [sectorObstruction₄_eq_pullback, fourthInvariant, fourthPullback_inv, neg_neg]

/-- Vanishing of the pullback is equivalent to existence of a genuine
crossed extension carrying the specified lift. -/
theorem nonempty_liftedExtension_iff_fourthKInvariant [Finite G]
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal] :
    Nonempty (LiftedExtension D) ↔ fourthPullback D (fourthKInvariant k C nd) = 0 := by
  rw [nonempty_liftedExtension_iff_pullback nd, fourthInvariant, fourthPullback_inv, neg_eq_zero]

end CatLib.BraidedAut
