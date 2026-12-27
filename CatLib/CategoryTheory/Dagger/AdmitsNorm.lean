/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:23:10 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Dagger.Positive
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Existence of C*-norms on a fixed dagger

The witness uses the given objects, morphisms, addition and complex scalar action.
The characterization by seminorms is useful for constructing the witness from
an operator norm on a direct sum of finite-dimensional spaces.
-/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Filter Topology
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C]

/-- The given adjoints admit a compatible complete C*-norm. -/
class AdmitsCStarNorm [d : DaggerCategory C] : Prop where
  exists_compatible : ∃ c : CStarCategory C, c.toDaggerCategory = d

instance (priority := low) CStarCategory.admitsNorm [c : CStarCategory C] :
    AdmitsCStarNorm C := ⟨c, rfl⟩

namespace AdmitsCStarNorm
variable [d : DaggerCategory C]

/-- Algebraic positivity follows for these very adjoints. -/
instance (priority := low) positive [AdmitsCStarNorm C] : PositiveDagger C := by
  obtain ⟨c,h⟩ := exists_compatible (C := C)
  rw [← h]
  exact @CStarCategory.positiveDagger C _ _ _ c

/-- Existence of compatible norms also forces conjugate linearity. -/
theorem linear [AdmitsCStarNorm C] : DaggerLinear C := by
  obtain ⟨c,h⟩ := exists_compatible (C := C)
  rw [← h]
  exact @DaggerLinear.mk C _ _ _ c.toDaggerCategory c.dagger_add c.dagger_smul

/-- Choose compatible norms, with the original dagger retained definitionally.
This lets constructions on a fixed dagger use the analytic C*-category API. -/
@[instance_reducible] def toCStarCategory [AdmitsCStarNorm C] : CStarCategory C :=
  let c := (exists_compatible (C := C)).choose
  have e : c.toDaggerCategory = d := (exists_compatible (C := C)).choose_spec
  { c with
    toDaggerCategory := d
    dagger_add := by rw [← e]; exact c.dagger_add
    dagger_smul := by rw [← e]; exact c.dagger_smul
    norm_comp_dagger := by rw [← e]; exact c.norm_comp_dagger
    comp_dagger_positive := by rw [← e]; exact c.comp_dagger_positive }

/-- The seminorm criterion for a fixed conjugate-linear dagger. -/
theorem iff_seminorms [DaggerLinear C] : AdmitsCStarNorm C ↔ IsCStarPositive C ∧
    ∃ N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y),
    (∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
      (∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
        (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
          ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0)) ∧
      (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
      ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2 := by
  constructor
  · intro h
    refine ⟨PositiveDagger.cstarPositive, ?_⟩
    obtain ⟨c,hc⟩ := h.exists_compatible
    rw [← hc]
    let N (X Y : C) : Seminorm ℂ (X ⟶ Y) := by
      let := CStarCategory.homNormedAddCommGroup X Y
      let := CStarCategory.homNormedSpace X Y
      exact normSeminorm ℂ _
    refine ⟨N, ?_, ?_,
      fun _ _ _ f g => CStarCategory.norm_comp_le f g,
      fun _ _ f => CStarCategory.norm_comp_dagger f⟩
    · intro X Y f
      let := CStarCategory.homNormedAddCommGroup X Y
      change ‖f‖ = 0 → f = 0
      exact norm_eq_zero.mp
    · intro X Y u hu
      let := CStarCategory.homNormedAddCommGroup X Y
      let := CStarCategory.complete X Y
      have hc : CauchySeq u := by
        rw [Metric.cauchySeq_iff]
        simp only [dist_eq_norm]
        exact hu
      obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨x,tendsto_iff_norm_sub_tendsto_zero.mp hx⟩

  · rintro ⟨hpos,N,sep,complete,comp,sq⟩
    let n (X Y : C) : Norm (X ⟶ Y) := ⟨N X Y⟩
    let core (X Y : C) : letI := n X Y; NormedSpace.Core ℂ (X ⟶ Y) := by
      let := n X Y
      exact {
        norm_nonneg f := apply_nonneg (N X Y) f
        norm_smul r f := (N X Y).smul' r f
        norm_triangle f g := map_add_le_add (N X Y) f g
        norm_eq_zero_iff f := ⟨sep X Y f, fun h => h ▸ map_zero (N X Y)⟩ }
    refine ⟨⟨{
      toDaggerCategory := d
      dagger_add := DaggerLinear.add
      dagger_smul := DaggerLinear.smul
      homNorm := n
      normCore := core
      complete := fun X Y => ?_
      norm_comp_le := comp _ _ _
      norm_comp_dagger := sq _ _
      comp_dagger_positive := fun f => hpos f }, rfl⟩⟩
    let := n X Y
    let := NormedAddCommGroup.ofCore (core X Y)
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    rw [Metric.cauchySeq_iff] at hu
    simp only [dist_eq_norm] at hu
    obtain ⟨x,hx⟩ := complete X Y u hu
    exact ⟨x,tendsto_iff_norm_sub_tendsto_zero.mpr hx⟩

end AdmitsCStarNorm
end CatLib
