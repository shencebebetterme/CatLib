/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:41:38 +08:00
-/
import CatLib.FusionCategory.Grading.PicardExtensionCriterion

/-! The two pentagon conventions, change of group and the fiber over a lift. -/

open CategoryTheory CatLib BraidedAutEquivClass.LiftClasses MonoidalSimplex
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) {G : Type u} [Group G]
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]

open MonoidalCategory in
example {n : ℕ} (x : MonoidalSimplex (BraidedAut k C) n) :
    ∃ e : ∀ i : Fin (n+1), x.edge (le_refl i) ≅ 𝟙_ (BraidedAut k C),
      ∀ {i j : Fin (n+1)} (p : i ≤ j),
        x.triangle le_rfl p = unitEdgeLeft (e i) _ ∧
          x.triangle p le_rfl = unitEdgeRight (e j) _ :=
  x.exists_unit (BraidedAut.isCategoricalGroup k C)

example : ∃! κ, BraidedAut.IsFourthKInvariant k C nd κ :=
  ⟨_,BraidedAut.isFourthKInvariant k C nd,fun κ h =>
    (BraidedAut.isFourthKInvariant_iff k C nd κ).mp h⟩

example {H : Type (u+1)} [Group H] (e : G ≃* H)
    {ρ : G →* BraidedAutEquivClass k C}
    (d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g) :
    sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClassAlong e d) =
        fourthPullback D (BraidedAut.fourthInvariant k C nd) ∧
    -sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClassAlong e d) =
        fourthPullback D (BraidedAut.fourthKInvariant k C nd) :=
  ⟨BraidedAut.sectorObstruction₄_eq_pullback e nd d,
    BraidedAut.short_sectorObstruction₄_eq_pullback e nd d⟩

example {H : Type u} [Group H] (f : H →* G) (x)
    (h : BraidedAut.IsFourthObstruction nd D x) :
    BraidedAut.IsFourthObstruction nd (Discrete.monoidalFunctor f ⋙ D)
      (scalarPullback kˣ f 4 x) := by
  rw [BraidedAut.isFourthObstruction_iff, fourthPullback_precomp]
  rw [(BraidedAut.isFourthObstruction_iff nd D x).mp h]

variable [Finite G]

example : Nonempty (LiftedExtension D) ↔ BraidedAut.IsFourthObstruction nd D 0 := by
  rw [BraidedAut.nonempty_liftedExtension_iff_fourthKInvariant nd D,
    BraidedAut.isFourthObstruction_iff,eq_comm]

example (h : fourthPullback D (BraidedAut.fourthKInvariant k C nd) = 0) :
    ∃ T : AddTorsor (groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (LiftedExtension.Classes D), ∀ ξ (E F : LiftedExtension D),
        T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwist ξ E F := by
  obtain ⟨κ,q,t⟩ := BraidedAut.fourth_obstruction_classification (G := G) nd
  rw [← (q _).mp (BraidedAut.isFourthKInvariant k C nd)] at t
  exact (t D).2.2 h

#print axioms CatLib.MonoidalSimplex.exists_unit
#print axioms CatLib.PicardModule.forgetNames_surjective
#print axioms CatLib.PicardModule.isFourthKInvariant_iff_simplicial
#print axioms CatLib.PicardModule.labelledEquiv
#print axioms CatLib.PicardModule.LabelledSimplex.normalize_scale
#print axioms CatLib.BraidedAut.isFourthKInvariant_iff
#print axioms CatLib.BraidedAut.sectorObstruction₄_eq_pullback
#print axioms CatLib.BraidedAut.isFourthObstruction_iff
#print axioms CatLib.BraidedAut.fourth_obstruction_classification
