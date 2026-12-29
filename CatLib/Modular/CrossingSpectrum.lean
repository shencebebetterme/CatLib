/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:31:06 +08:00
-/
module

public import CatLib.Modular.SelfCrossing

/-! # The crossing spectrum of a multiplicity-free square

The trace fixes a linear equation in the square roots of the output
twists. We work with the crossing multiplied by the input twist.
The channel argument is generalized from Ce Shen's proof for cubic
global dimensions in `CatLib.FusionCategory.SmallGlobal.CubicSpectrum`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C) (i : SimpleClass C)
local notation "X" => i.rep
local notation "t" => twistScalar k r
local notation "d" => ribbonSimpleDimensionOver k r

/-- A scalar on the indicated output channel of the normalized crossing. -/
def CrossingEigenvalue (j : SimpleClass C) (z : k) : Prop :=
  ∀ f : j.rep ⟶ X ⊗ X, f ≫ (t i • (β_ X X).hom) = z • f

theorem crossingEigenvalue_exists (j : SimpleClass C)
    (m : fusionMultiplicity k X X j.rep ≤ 1) :
    ∃ z, CrossingEigenvalue k r i j z ∧ (0 < fusionMultiplicity k X X j.rep → z ^ 2 = t j) := by
  by_cases h : 0 < fusionMultiplicity k X X j.rep
  · obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h
    have span := (finrank_eq_one_iff_of_nonzero' f n).mp (le_antisymm m h)
    obtain ⟨c,hc⟩ := span (f ≫ (t i • (β_ X X).hom))
    refine ⟨c,?_,fun _ => smul_left_injective k n ?_⟩
    · intro u
      obtain ⟨l,rfl⟩ := span u
      rw [Linear.smul_comp,← hc,smul_comm]
    have sq := channelCrossing_sq k r i j f
    change (f ≫ (t i • (β_ X X).hom)) ≫ (t i • (β_ X X).hom) = _ at sq
    rwa [← hc,Linear.smul_comp,← hc,smul_smul,← pow_two] at sq
  refine ⟨0,fun f => ?_,fun hh => (h hh).elim⟩
  have e : f = 0 := by
    by_contra n
    exact h (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩)
  simp [e]

theorem crossing_spectrum [Fintype (SimpleClass C)]
    (m : ∀ j : SimpleClass C, fusionMultiplicity k X X j.rep ≤ 1) :
    ∃ z : SimpleClass C → k, (∀ j, CrossingEigenvalue k r i j (z j)) ∧
      (∀ j, 0 < fusionMultiplicity k X X j.rep → z j ^ 2 = t j) ∧
      t i ^ 2 * d i = ∑ j, (fusionMultiplicity k X X j.rep : k) * (z j * d j) := by
  choose z hz hs using fun j => crossingEigenvalue_exists k r i j (m j)
  refine ⟨z,hz,hs,(twist_sq_dimension k r i).trans ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  have eq : channelCrossing k r i j = z j • LinearMap.id := by
    ext f
    exact hz j f
  rw [eq,map_smul,LinearMap.trace_id,smul_eq_mul]
  unfold fusionMultiplicity
  ring

end CatLib.FusionCenter
