/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:10 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialSimplicity

/-! # Simple central lines from a monomial crossing on a singleton -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.MonomialCrossing
open CategoryTheory MonoidalCategory FusionChannels FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]
    {M : Type} [Fintype M] [DecidableEq M] {N : Rules I M}
    {P : MonomialCrossing N k} {D : N.Recoupling k} (p : P.Hexagon D)
    {g : I} (hg : ∀ i, i ∈ P.support ↔ g = i)
include hg

omit [Fintype I] [Fintype M] in
theorem fixed (b : I) : P.σ b g = g :=
  ((hg _).mp (P.mem b _ ((hg _).mpr rfl))).symm

attribute [local instance] centerRigid FusionCategory.center

theorem simple_line [IsAlgClosed k] [CharZero k] [RigidCategory D.Space] :
    Simple (P.central D p) := by
  apply simple p ((hg _).mpr rfl)
  intro i hi
  obtain rfl := (hg i).mp hi
  exact ⟨N.unit, g, N.unitSlot, by simp [N.unit_right], fixed hg _⟩

/-- The diagonal entry of the crossing is the categorical self-braiding. -/
theorem self_braiding (r : k) (h : ∀ c u, N.allows g g c u → P.R g g c = r) :
    (β_ (P.central D p) (P.central D p)).hom =
      r • 𝟙 (P.central D p ⊗ P.central D p) := by
  apply Center.ext
  change P.cross P.carrier = r • 𝟙 (N.tensor P.carrier P.carrier)
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b u ad x y
  by_cases ha : a ∈ P.support
  · by_cases hb : b ∈ P.support
    · obtain rfl := (hg a).mp ha
      obtain rfl := (hg b).mp hb
      have e := congrArg (fun t => N.pure P.carrier P.carrier g t c u (P.v g) (P.v t))
        (fixed hg g)
      rw [← P.span _ x, ← P.span _ y]
      simp only [component_smul_apply,component_id,map_smul,LinearMap.smul_apply,
        P.cross_v _ _ _ _ ha,e,h c u ad]
    · simp [P.off hb y]
  · simp [P.off ha x]

end CatLib.FusionMultiplicity.Rules.MonomialCrossing
