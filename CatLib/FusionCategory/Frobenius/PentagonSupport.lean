/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:56:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveReflections
public import CatLib.FusionCategory.Frobenius.ReducedTraces
public import CatLib.FusionCategory.Frobenius.DiskCentral

/-! # Four strands with rank-one perturbations in every rank -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Hexagon RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

/-- The word uses diagonals from a pentagon whose five twists are
scalar plus rank one. Other twists are unrestricted. -/
def PentagonSupport (s : List (stabilizer w)) : Prop :=
  ∃ i j k l m : ℕ, i < j ∧ j < k ∧ k < l ∧ l < m ∧ m ≤ n ∧
    (∀ g ∈ Set.range (diagonals w i j k l m), ScalarPlusRankOne (ρ g)) ∧
    ∀ g ∈ s, g ∈ Set.range (diagonals w i j k l m)

theorem trace_of_pentagon [FiniteDimensional ℂ V]
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {s : List (stabilizer w)} (h : PentagonSupport ρ s)
    (u : List (stabilizer w)) (sub : ∀ g ∈ u, g ∈ s) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ u.prod)) := by
  obtain ⟨i,j,k,l,m,a,b,c,d,e,r,t⟩ := h
  exact pentagon_traces ρ q a b c d e r u (fun g hg => t g (sub g hg))

variable {u : Fin 4 → I} (σ : Representation ℂ (stabilizer u) V)

theorem diagonal_of_partner {g t : stabilizer u} (hg : g ∈ intervalGenerators u)
    (bad : ¬ Commute g t) : g ∈ Set.range (diagonals u 0 1 2 3 4) := by
  obtain ⟨i,l,h,e⟩ := hg
  by_cases small : l ≤ 1
  · have one : g = 1 := by
      apply Subtype.ext
      rw [← e]
      interval_cases l
      · rfl
      rw [twist_one]; rfl
    exact (bad (one.symm ▸ Commute.one_left _)).elim
  by_cases all : l = 4
  · apply False.elim
    apply bad
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,← e,all,show i = 0 by omega,full_interval]
    exact (full_central _).eq
  have a : g = Hexagon.loop u i (i+l) := by
    apply Subtype.ext
    rw [loop_val (by omega) h,Nat.add_sub_cancel_left,e]
  rw [a]
  rcases (by omega : l = 2 ∨ l = 3) with rfl|rfl
  · have : i ≤ 2 := by omega
    interval_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  have : i ≤ 1 := by omega
  interval_cases i
  · exact ⟨3,rfl⟩
  exact ⟨4,rfl⟩

/-- Only the five proper interval twists need be rank-one perturbations.
Neither rigidity nor a bound on the dimension is required. -/
theorem integralModel_four_diagonals [FiniteDimensional ℂ V] (irr : σ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g)
    (rank : ∀ g ∈ Set.range (diagonals u 0 1 2 3 4), ScalarPlusRankOne (σ g)) :
    IntegralModel σ := by
  apply (integralModel_iff_interval_traces σ irr q).mpr
  apply (interval_traces_iff_reduced σ q).mpr
  intro l _ _ gen need
  apply pentagon_traces σ q (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3)
    (by decide : 3 < 4) le_rfl rank
  intro g hg
  obtain ⟨t,_,h⟩ := need.1 _ hg
  exact diagonal_of_partner (gen _ hg) h

theorem integralModel_four_reflections_all [FiniteDimensional ℂ V] (irr : σ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer u), QuasiUnipotent σ g)
    (rank : IntervalReflections σ) : IntegralModel σ := by
  apply integralModel_four_diagonals σ irr q
  rintro _ ⟨i,rfl⟩
  apply rank
  fin_cases i <;> simp [diagonals] <;> exact loop_mem (by decide) (by decide)

end CatLib.Frobenius.External
