/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:19:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShiftedTraces

/-! # Low-rank integrality for four strands with scalar plus rank-one twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

private theorem crosses {x y : stabilizer w} {i a j b : ℕ}
    (hi : i+a ≤ n) (hj : j+b ≤ n)
    (ex : twist (strand n) i a = x.val) (ey : twist (strand n) j b = y.val)
    (bad : ¬ Commute (ρ x) (ρ y)) :
    (i < j ∧ j < i+a ∧ i+a < j+b) ∨ (j < i ∧ i < j+b ∧ j+b < i+a) := by
  by_contra h
  apply bad
  apply Commute.map
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,← ex,← ey]
  by_cases d : i+a ≤ j
  · exact (Intervals.disjoint (strand_artin n) _ _ _ _ hj d).eq
  by_cases e : j+b ≤ i
  · exact (Intervals.disjoint (strand_artin n) _ _ _ _ hi e).symm.eq
  by_cases u : i ≤ j ∧ j+b ≤ i+a
  · exact (nested (strand_artin n) _ _ _ _ hi u.1 u.2).eq
  exact (nested (strand_artin n) _ _ _ _ hj (by omega) (by omega)).symm.eq

/-- Three pairwise crossing intervals require six different endpoints. -/
theorem triangle_free_four (count : n ≤ 4) :
    TriangleFree (ρ '' intervalGenerators w) := by
  rintro _ ⟨x,⟨i,a,hi,ex⟩,rfl⟩ _ ⟨y,⟨j,b,hj,ey⟩,rfl⟩ _ ⟨z,⟨k,c,hk,ez⟩,rfl⟩
  by_contra! bad
  have p := crosses ρ hi hj ex ey bad.1
  have q := crosses ρ hj hk ey ez bad.2.1
  have r := crosses ρ hk hi ez ex bad.2.2
  omega

variable [FiniteDimensional ℂ V]

theorem interval_two (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    Tests (ρ '' intervalGenerators w) 2 := by
  intro l hl len
  rcases l with _|⟨X,_|⟨Y,_|⟨Z,l⟩⟩⟩
  · simp only [List.prod_nil,LinearMap.trace_one]
    exact isIntegral_natCast _
  · obtain ⟨x,hx,rfl⟩ := hl X (by simp)
    rw [List.prod_singleton]
    exact (q x (intervalGenerators_twist w hx)).trace
  · obtain ⟨x,hx,rfl⟩ := hl X (by simp)
    obtain ⟨y,hy,rfl⟩ := hl Y (by simp)
    rw [List.prod_cons,List.prod_singleton,← map_mul]
    exact (quasi_product q (intervalGenerators_pair w hx hy)).trace
  simp at len

def IntervalReflections : Prop := ∀ g ∈ intervalGenerators w, ScalarPlusRankOne (ρ g)

theorem integralModel_of_reflections (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rank : IntervalReflections ρ) (dim : finrank ℂ V ≤ 3)
    (no : TriangleFree (ρ '' intervalGenerators w)) : IntegralModel ρ := by
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  intro l _ _ gen
  have r : ∀ X ∈ ρ '' intervalGenerators w, ScalarPlusRankOne X := by
    rintro _ ⟨g,hg,rfl⟩
    exact rank g hg
  rw [map_list_prod]
  apply trace_small r no (interval_two ρ q) dim _ _ _ le_rfl
  intro X hX
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hX
  exact ⟨g,gen g hg,rfl⟩

/-- In this case neither determinant finiteness nor rigidity is needed. -/
theorem integralModel_four_reflections (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rank : IntervalReflections ρ) (dim : finrank ℂ V ≤ 3)
    (count : n ≤ 4) : IntegralModel ρ :=
  integralModel_of_reflections ρ irr q rank dim (triangle_free_four ρ count)

end CatLib.Frobenius.External
