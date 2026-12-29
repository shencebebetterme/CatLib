/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:50:02 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Gram
public import CatLib.Classification.RankFive.Cubic.Spectrum
public import CatLib.Classification.RankFive.Characters
public import CatLib.Classification.RankFive.PerfectRows
public import CatLib.NumberTheory.IntegralDivLcm

/-! # From a rank-five category to the cubic spectrum -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

/-- A presentation of the five ordinary characters under the hypotheses
of the cubic case. It makes no assumption on the desired spectrum. -/
structure Case (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    extends Rows C where
  rank : Fintype.card (SimpleClass C) = 5
  pu : IsPseudoUnitary C
  perfect : Subsingleton (Skeleton C)ˣ
  deg : Module.finrank ℚ (dimensionField C) = 3

namespace Case

theorem nonempty (rank : Fintype.card I = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ K = 3) :
    Nonempty (Case C) := by
  let := Fintype.ofEquiv _ (rowEquiv rank)
  obtain ⟨P⟩ := Rows.nonempty (row_card rank) pu deg
  exact ⟨P,rank,pu,perfect,deg⟩

variable (P : Case C)

theorem low : 3 ≤ P.r := by
  have h := one_lt_codegree P.rank P.χ
  rw [P.first,Complex.natCast_re] at h
  have lo : 1 < P.r := by exact_mod_cast h
  by_contra! small
  exact no_codegree_two P.rank P.perfect P.χ (by rw [P.first,show P.r = 2 by omega]; norm_num)

theorem four : ¬ (P.r = 4 ∧ P.t = 4) := by
  rintro ⟨r,t⟩
  exact no_two_four P.rank P.perfect P.χ P.ψ P.ne
    (integral_row_of_small P.rank P.perfect (by rw [P.deg]; decide) P.χ P.first r.le)
    (integral_row_of_small P.rank P.perfect (by rw [P.deg]; decide) P.ψ P.second t.le)
    (by rw [P.first,r]; norm_num) (by rw [P.second,t]; norm_num)

theorem reciprocal : tr ((P.F.vector D)⁻¹) + ((P.r : ℝ)⁻¹ + (P.t : ℝ)⁻¹) = 1 := by
  let := Fintype.ofEquiv _ (rowEquiv P.rank)
  exact P.toRows.reciprocal P.rank (row_card P.rank) P.pu

theorem big : 17 < P.F.vector D 0 := by
  simpa using perfect_large P.rank P.perfect (by rw [P.deg]; decide)

def orbit (three : ¬ (P.r = 3 ∧ P.t = 3)) : Orbit P.r P.t where
  values := P.F.vector D
  rows := ⟨P.low,P.sorted,three,P.four⟩
  big := P.big
  positive i := (global_bounds P.F P.pu i).1
  top i := by simpa using (global_bounds P.F P.pu i).2
  reciprocal := P.reciprocal

variable (three : ¬ (P.r = 3 ∧ P.t = 3))
local notation "ℓ" => Nat.lcm P.r P.t

theorem normalized_integral : IsIntegral ℤ (D / (ℓ : ℂ)) := by
  apply ModularData.isIntegral_div_lcm P.positive.1.ne' P.positive.2.ne'
  · rw [← P.first]
    exact P.pu.codegree_divides _
  · rw [← P.second]
    exact P.pu.codegree_divides _

theorem scaled_eq : (P.orbit three).scaled = P.F.vector (D / (ℓ : ℂ)) := by
  rw [P.F.vector_div globalFPDim_mem_dimensionField ((dimensionField C).natCast_mem _)]
  funext i
  change P.F.vector D i / (ℓ : ℝ) = _
  simp only [Pi.div_apply,Frame.vector,map_natCast,Complex.natCast_re]

theorem scaled_mem : (P.orbit three).scaled ∈ P.F.order.toSubring := by
  rw [P.scaled_eq]
  exact P.F.mem_order ((dimensionField C).div_mem globalFPDim_mem_dimensionField ((dimensionField C).natCast_mem _))
    P.normalized_integral

theorem scaled_divides :
    ∃ k : ℤ, tr (P.orbit three).scaled ^ 3 = CyclicCubic.norm (P.orbit three).scaled * k := by
  rw [P.scaled_eq]
  apply P.F.norm_dvd ((dimensionField C).div_mem globalFPDim_mem_dimensionField ((dimensionField C).natCast_mem _))
  · intro τ
    have np : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.orbit three).rows.period_pos.ne'
    rw [map_div₀,map_natCast,div_div_div_cancel_right₀ np,← fp_codegree]
    exact P.pu.codegree_dNumber _ τ
  · intro i
    rw [← P.scaled_eq three]
    exact ((P.orbit three).scale_pos i).ne'

theorem spectrum {x : Triple} (m : P.F.order.Minimal x)
    (est : (P.orbit three).Estimates (spread x)) :
    P.r = 7 ∧ P.t = 7 ∧ tr (P.F.vector D) = 42 ∧ CyclicCubic.norm (P.F.vector D) = 343 ∧ spread x = 7 :=
  (P.orbit three).spectrum m (P.scaled_mem three)
    (m.gram (column P.F) (column_mem P.F P.pu) _ (gram P.F P.pu)) (P.scaled_divides three) est
    (nine_trace P.F P.rank P.pu P.perfect P.deg m)

end Case

end CatLib.RankFive.Cubic
