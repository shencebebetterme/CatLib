/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:40:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardFourthObstruction
public import CatLib.FusionCategory.Grading.LiftedTorsor

/-! # The universal fourth obstruction and extensions with a prescribed lift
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

open BraidedAutEquivClass LiftClasses MonoidalSimplex
variable {G : Type u} [Group G] (nd : IsMugerNondegenerate C)

variable [Finite G]

local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

/-- A single class on the monoidal nerve controls all lifts. The class
detected by the sector pentagon is its pullback. When this vanishes the
fiber consists of the equivalence classes of actual crossed extensions.
Third cohomology acts by twisting their associativity constraints.

See quantum-topology R1133, part (2), 4934c65, copyright 2026
Anthropic PBC, Apache-2.0. The coefficient group here is the group
of units of an algebraically closed characteristic-zero field. -/
theorem fourth_obstruction_classification :
    ∃ κ : FourthCohomology (BraidedAut k C) kˣ,
      (∀ κ', IsFourthKInvariant k C nd κ' ↔ κ' = κ) ∧
      ∀ (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal],
        (∀ x, IsFourthObstruction nd L x ↔ x = fourthPullback L κ) ∧
        (Nonempty (LiftedExtension L) ↔ fourthPullback L κ = 0) ∧
        (fourthPullback L κ = 0 →
          ∃ T : AddTorsor H³ (LiftedExtension.Classes L), ∀ (ξ : H³) (E F : LiftedExtension L),
            T.vadd ξ E.classOf = F.classOf ↔ LiftedExtension.IsTwist ξ E F) := by
  refine ⟨fourthKInvariant k C nd,isFourthKInvariant_iff k C nd,fun L _ => ?_⟩
  have e := nonempty_liftedExtension_iff_fourthKInvariant nd L
  exact ⟨isFourthObstruction_iff nd L,e,fun h => LiftedExtension.exists_torsor nd (e.mpr h)⟩

end CatLib.BraidedAut
