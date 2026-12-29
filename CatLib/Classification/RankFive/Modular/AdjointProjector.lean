/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:29:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointProjectorCorner
import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Adjacent projector relations for the adjoint A₂ rule at level four

In the tensor cube of simple 3 both local projections have image with
two simple summands, the unit and simple 1. The unit has multiplicity one
in the whole cube. The trace of the overlap therefore determines the
remaining coefficient. These relations hold in every realization, for
every spherical pivot and every choice of retracts, before choosing any
braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)

local notation "X" => SimpleClass.rep (e 3)
local notation "Y" => SimpleClass.rep (e 4)
local notation "T" => ((X ⊗ X) ⊗ X)
include h

private theorem unit_rank (A : C) :
    Module.finrank ℂ (𝟙_ C ⟶ A) = Module.finrank ℂ ((e 0).rep ⟶ A) := by
  rw [unit h]
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq.symm

/-- The unit occurs once in the tensor cube. -/
theorem cube_unit_rank : Module.finrank ℂ (𝟙_ C ⟶ T) = 1 := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [unit_rank h]
  have r := hom_finrank_map_eq_sum_simples ℂ (tensorRight X) (e 0).rep (X ⊗ X)
  rw [← e.sum_comp] at r
  change Module.finrank ℂ ((e 0).rep ⟶ T) =
    ∑ j, categoryTable ℂ e 3 3 j * categoryTable ℂ e j 3 0 at r
  rw [r,h]
  decide +kernel

/-- The two retracts required by the local relations always exist. -/
theorem projector_retracts :
    Nonempty (Retract Y (X ⊗ X)) ∧ Nonempty (Retract (𝟙_ C) T) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  rw [(IsMultifusionCategory.semisimple (k := ℂ) (X ⊗ X)).retract_iff_finrank_pos ℂ,
    (IsMultifusionCategory.semisimple (k := ℂ) T).retract_iff_finrank_pos ℂ, cube_unit_rank h]
  refine ⟨?_, Nat.zero_lt_one⟩
  change 0 < categoryTable ℂ e 3 3 4
  rw [h]
  decide +kernel

private theorem pair_rank (i j : Fin 5) :
    Module.finrank ℂ ((e i).rep ⊗ (e j).rep ⟶ (e i).rep ⊗ (e j).rep) =
      ∑ l, rule i j l * rule i j l := by
  let := Fintype.ofEquiv (Fin 5) e
  let A := (e i).rep ⊗ (e j).rep
  have r := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) A A
  rw [← e.sum_comp] at r
  rw [← h]
  refine r.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (Module.finrank ℂ ((e l).rep ⟶ A) * ·)
    (simple_hom_finrank_swap ℂ (e l).rep A).symm

theorem left_fixes_unit (v : Retract Y (X ⊗ X)) (u : Retract (𝟙_ C) T) :
    u.i ≫ leftProjector v = u.i ∧ leftProjector v ≫ u.r = u.r := by
  rw [leftProjector_eq,Category.assoc]
  refine retract_fixes_unit _ _ ?_ (cube_unit_rank h)
  rw [unit_rank h]
  change categoryTable ℂ e 4 3 0 = 1
  rw [h]
  decide +kernel

theorem right_fixes_unit (v : Retract Y (X ⊗ X)) (u : Retract (𝟙_ C) T) :
    u.i ≫ rightProjector v = u.i ∧ rightProjector v ≫ u.r = u.r := by
  rw [rightProjector_eq,Category.assoc]
  refine retract_fixes_unit _ _ ?_ (cube_unit_rank h)
  rw [unit_rank h]
  change categoryTable ℂ e 3 4 0 = 1
  rw [h]
  decide +kernel


/-- Compression of the right projection by the left one. -/
theorem left_right_left (p : PivotalStructure C) (hp : p.IsSpherical)
    (v : Retract Y (X ⊗ X)) (u : Retract (𝟙_ C) T) :
    let t := (pivotalDimension ℂ p X + 1)⁻¹
    leftProjector v ≫ rightProjector v ≫ leftProjector v =
      t • leftProjector v + (1 - t) • unitProjector u := by
  obtain ⟨_,d₁,d₂⟩ := pivotal_ne h p hp
  obtain ⟨hi,hr⟩ := left_fixes_unit h v u
  rw [leftProjector_eq] at hi hr
  rw [Category.assoc] at hr
  dsimp only
  rw [leftProjector_eq]
  refine projector_corner p d₁ d₂ (leftRetract v) u (rightProjector v) ?_ ?_
    hi hr (right_fixes_unit h v u).1 ?_
  · rw [pair_rank h 4 3]
    decide +kernel
  · rw [pivotalDimension_tensor,pivotal_four h p hp,sq]
  · rw [← leftProjector_eq]
    exact adjacent_trace p v (pivotal_four h p hp)

/-- Compression of the left projection by the right one. -/
theorem right_left_right (p : PivotalStructure C) (hp : p.IsSpherical)
    (v : Retract Y (X ⊗ X)) (u : Retract (𝟙_ C) T) :
    let t := (pivotalDimension ℂ p X + 1)⁻¹
    rightProjector v ≫ leftProjector v ≫ rightProjector v =
      t • rightProjector v + (1 - t) • unitProjector u := by
  obtain ⟨_,d₁,d₂⟩ := pivotal_ne h p hp
  obtain ⟨hi,hr⟩ := right_fixes_unit h v u
  rw [rightProjector_eq] at hi hr
  rw [Category.assoc] at hr
  dsimp only
  rw [rightProjector_eq]
  refine projector_corner p d₁ d₂ (rightRetract v) u (leftProjector v) ?_ ?_
    hi hr (left_fixes_unit h v u).1 ?_
  · rw [pair_rank h 3 4]
    decide +kernel
  · rw [pivotalDimension_tensor,pivotal_four h p hp,sq]
  · rw [← rightProjector_eq,pivotalScalarTrace_cyclic]
    exact adjacent_trace p v (pivotal_four h p hp)

end CatLib.AdjointThreeFour
