/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:44:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HexagonGenerators
public import CatLib.FusionCategory.Frobenius.NonscalarIntervals

/-! # Rank-three representations with all marks active -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid OrderedCover RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem reflections_of_active (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (hn : 4 ≤ n) (inf : ¬ FiniteLineOrbit ρ)
    (active : ¬ Motion.Inactive ρ) : IntervalReflections ρ := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  have prime : (finrank ℂ V).Prime := dim.symm ▸ Nat.prime_three
  have ns (i j) (h : Chords.Required n i j False) : ¬ Scalar (ρ (Hexagon.loop w i j)) := by
    intro s
    apply active
    apply Motion.inactive_of_short ρ irr prime inf (by omega) h.1.2.1 _ s
    have := h.1.1
    rcases h.2 with h|h|h
    · exact h.2.elim
    · exact .inl h
    exact .inr ⟨by omega,h⟩
  rcases hn.eq_or_lt with e|hn
  · subst n
    apply reflections_of_nonscalar ρ irr q dim le_rfl
    rintro ⟨i,j,h,_,s⟩
    exact ns i j ⟨h,Or.inr (by unfold Chords.Proper at h; omega)⟩ s
  apply reflections_of_no_regular ρ irr q dim
  intro i j proper reg
  obtain ⟨rfl,h⟩ := (diagram_of_required ρ irr q ns).balanced hn proper reg
  exact Motion.diameter ρ irr prime inf ns h proper.2.1 reg

theorem integralModel_rank_three_active (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) (hn : 4 ≤ n) (inf : ¬ FiniteLineOrbit ρ)
    (active : ¬ Motion.Inactive ρ) : IntegralModel ρ := by
  by_cases simple : (ordered ρ).IsIrreducible
  · exact integralModel_rank_three_reflections ρ irr q
      (reflections_of_active ρ simple q dim hn inf active) dim.le
  exact integralModel_of_reducible ρ irr q simple (.inl (by omega))

end CatLib.Frobenius.External
