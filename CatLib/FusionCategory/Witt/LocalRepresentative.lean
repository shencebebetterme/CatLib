/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:32:47 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CondensationCriterion

/-! # Representatives defined by properties preserved under condensation

A property that descends to local modules over maximal connected étale
algebras can be tested on any completely anisotropic representative.
The property itself only needs to be defined on standard Witt models.
-/

@[expose] public section
noncomputable section
namespace CatLib.NondegenerateBraidedFusion
open CategoryTheory MonoidalCategory CondensableAlgebraClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : NondegenerateBraidedFusion k)

/-- Witt comparison against a minimal target needs condensation on one side only. -/
theorem wittClass_eq_iff_local_anisotropic {A : X.C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (m : IsMax (of h))
    (a : IsCompletelyAnisotropic k Y.C) :
    X.wittClass = Y.wittClass ↔ Nonempty (LinearBraidedEquivalence k (X.localModel h).C Y.C) := by
  rw [← X.wittClass_localModel h]
  exact wittClass_eq_iff_braided _ _ (X.localModel_anisotropic h m) a

/-- For properties of presentations the resulting standard model need
only be equivalent to the given category. No transport of the extra
structure to a fixed underlying type is required. -/
theorem exists_representative_iff (a : IsCompletelyAnisotropic k X.C)
    (P : Witt.Model k → Prop)
    (step : ∀ (M : Witt.Model k), P M →
      ∀ (A : M.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A),
        IsMax (of h) → P (M.condense A h)) :
    (∃ M : Witt.Model k, Witt.classOf M = X.wittClass ∧ P M) ↔
      ∃ M : Witt.Model k, Nonempty (LinearBraidedEquivalence k M.C X.C) ∧ P M := by
  constructor
  · rintro ⟨M,e,p⟩
    obtain ⟨A,i,h,m⟩ := M.exists_maximal
    refine ⟨M.condense A h,?_,step M p A h m⟩
    exact (M.wittClass_eq_iff_local_anisotropic X h m a).mp ((wittClass_model M).trans e)
  · rintro ⟨M,⟨E⟩,p⟩
    exact ⟨M,(X.wittClass_eq (M := M) E).symm,p⟩

end CatLib.NondegenerateBraidedFusion
