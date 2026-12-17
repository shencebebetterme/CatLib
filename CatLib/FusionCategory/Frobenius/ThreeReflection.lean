/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:43:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedTraces

/-! # Projective number-ring models for three strands in arbitrary rank

After omitting commuting twists, only the two adjacent pair twists
remain. If either is a rank-one perturbation of a scalar root of unity,
the integral character criterion applies without any rigidity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid ColoredBraid Sphere Disk Disk.Intervals RankOneUpdate Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} (w : Fin 3 → I) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

def adjacentTwist (i : Fin 2) : stabilizer w :=
  (TwistProduct.disk (interval_twist 3 i.val 2 (by omega))).colored w

theorem adjacentTwist_mem (i : Fin 2) : adjacentTwist w i ∈ intervalGenerators w :=
  ⟨_,_,by show i.val + 2 ≤ 3; omega,rfl⟩

theorem adjacent_of_noncommuting {x y : stabilizer w}
    (hx : x ∈ intervalGenerators w) (hy : y ∈ intervalGenerators w) (c : ¬ Commute x y) :
    x = adjacentTwist w 0 ∨ x = adjacentTwist w 1 := by
  obtain ⟨i,l,hi,eq⟩ := hx
  obtain ⟨j,m,hj,ey⟩ := hy
  have long : 2 ≤ l := by
    by_contra h
    apply c
    have e : x = 1 := by
      apply Subtype.ext
      rw [← eq]
      rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl
      · rfl
      rw [twist_one]; rfl
    rw [e]
    exact Commute.one_left _
  have short : l < 3 := by
    by_contra h
    apply c
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,← eq,← ey]
    exact (nested (strand_artin 3) i l j m hi (by omega) (by omega)).eq
  have two : l = 2 := by omega
  subst l
  rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
  · exact .inl (Subtype.ext eq.symm)
  · exact .inr (Subtype.ext eq.symm)

variable {w}
theorem integralModel_three_of_reflection_quasi (ρ : Representation ℂ (stabilizer w) V)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (pair : ScalarPlusRankOne (ρ (adjacentTwist w 1)) ∨
      ScalarPlusRankOne (ρ (adjacentTwist w 0))) :
    IntegralModel ρ := by
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  apply (interval_traces_iff_reduced ρ q).mpr
  intro l _ _ gen h
  have cover (x) (hx : x ∈ l) : x = adjacentTwist w 0 ∨ x = adjacentTwist w 1 := by
    obtain ⟨y,hy,c⟩ := h.1 x hx
    exact adjacent_of_noncommuting w (gen x hx) (gen y hy) c
  apply (h.2 _).elim
  rcases pair with p|p
  · exact ⟨_,adjacentTwist_mem w 0,_,adjacentTwist_mem w 1,cover,p⟩
  · exact ⟨_,adjacentTwist_mem w 1,_,adjacentTwist_mem w 0,fun x hx => (cover x hx).symm,p⟩

theorem integralModel_three_of_reflection (ρ : Representation ℂ (stabilizer w) V)
    (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (pair : (Periodic ρ (adjacentTwist w 0) ∧ ScalarPlusRankOne (ρ (adjacentTwist w 1))) ∨
      (Periodic ρ (adjacentTwist w 1) ∧ ScalarPlusRankOne (ρ (adjacentTwist w 0)))) :
    IntegralModel ρ :=
  integralModel_three_of_reflection_quasi ρ irr q (pair.imp And.right And.right)

end CatLib.Frobenius.External
