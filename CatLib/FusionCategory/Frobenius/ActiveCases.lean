/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:40:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExceptionalChords
public import CatLib.FusionCategory.Frobenius.FoldModel
public import CatLib.FusionCategory.Frobenius.MotionRank

/-! # Remaining active configurations for the local trace test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open Module ArtinBraid Sphere ColoredBraid OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

/-- Necessary conditions for an active counterexample. The motion
conditions are automatic in prime rank. -/
structure TraceCase : Prop where
  active : Active ρ n
  infinite : ¬ FiniteLineOrbit ρ
  exceptional : 4 ≤ n → ExceptionalSupport ρ
  simple : finrank ℂ V ≤ 5 ∨ (finrank ℂ V).Prime → (ordered ρ).IsIrreducible
  motion : (finrank ℂ V).Prime → Motion.SimpleMotions ρ
  length : Motion.SimpleMotions ρ → n ≤ (finrank ℂ V)^2 + 1
  periodic : Motion.SimpleMotions ρ → (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    n ≤ 2 * finrank ℂ V
  four : n = 4 → (finrank ℂ V).Prime → ¬ ProperScalar ρ
  outside : n = 4 → Motion.Inactive ρ →
    (¬ ∃ i, ∀ j, w j = w i → j = i) ∧ ¬ ((ordered ρ).IsIrreducible ∧ Odd (finrank ℂ V))

theorem traceCase_of_failure (active : Active ρ n) (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (bad : ¬ IntegralModel ρ) : TraceCase ρ := by
  have large : 3 < finrank ℂ V := by
    by_contra! small
    exact bad (integralModel_through_three ρ irr q rig small)
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  have infinite : ¬ FiniteLineOrbit ρ := by
    have := stabilizer_fg w
    exact fun h => bad (integralModel_of_finite_line ρ irr q rig h)
  have simple (h : finrank ℂ V ≤ 5 ∨ (finrank ℂ V).Prime) : (ordered ρ).IsIrreducible := by
    by_contra red
    exact bad (integralModel_of_reducible ρ irr q red h)
  refine ⟨active,infinite,fun hn => exceptionalSupport_of_failure ρ irr q hn bad,simple,
    fun prime => Motion.simpleMotions_of_prime ρ active (simple (.inr prime)) prime infinite,
    Motion.strand_bound active,Motion.strand_bound_periodic active,?_,?_⟩
  · rintro rfl prime sc
    exact bad (integralModel_four_prime_scalar ρ irr q rig prime sc)
  rintro rfl off
  exact not_or.mp (fun fold => bad (integralModel_four_inactive ρ irr q rig off fold))

theorem integralModel_of_traceCase {P : Prop}
    (test : ∀ {m : ℕ}, 4 ≤ m → ∀ u : Fin m → I,
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (stabilizer u) W), 4 ≤ finrank ℂ W → TraceCase σ →
      σ.IsIrreducible → (Set.range fun g => LinearMap.det (σ g)).Finite →
      (∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g) →
      (P → ∀ g ∈ twists (stabilizer u), Periodic σ g) →
      Parabolic (twists (stabilizer u)) (Rep.of (σ.linHom σ)) → IntegralModel σ)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (per : P → ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) : IntegralModel ρ := by
  apply integralModel_of_active (P := P) _ (support_le ρ) le_rfl irr q per rig
  intro m hm _ u W _ _ _ σ _ _ active simple finite quasi periodic rigid _
  by_cases large : 4 ≤ finrank ℂ W
  · by_contra bad
    exact bad (test hm u σ large (traceCase_of_failure σ active simple quasi rigid bad)
      simple finite quasi periodic rigid)
  exact integralModel_through_three σ simple quasi rigid (by omega)

end CatLib.Frobenius.External.Profile
