/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:06:10 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # Self-dual cups and normalized double-dual lifts of a simple object -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

include k in
/-- The coevaluation of a self-dual simple object is nonzero. -/
theorem selfDualCup_ne_zero {X : C} [Simple X] (e : X ≅ Xᘁ) : selfDualCup e ≠ 0 := by
  intro h
  have hz : η_ X (Xᘁ) = 0 := by
    have hh := h =≫ (𝟙 X ⊗ₘ e.hom)
    simpa [selfDualCup, Category.assoc, tensorHom_comp_tensorHom] using hh
  exact simple_leftQuantumTrace_ne_zero k X (selfDualLift e)
    (End.ext (by simp [leftQuantumTrace, hz]))

/-- On a simple object the quantum trace determines a comparison with its double dual. -/
theorem simpleLift_eq_of_trace_eq {X : C} [Simple X] (f g : X ≅ (doubleDual C).obj X)
    (h : quantumDimension k f.hom = quantumDimension k g.hom) : f.hom = g.hom := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (f.hom ≫ g.inv)
  have hf : c • g.hom = f.hom := by simpa [Linear.smul_comp] using hc =≫ g.hom
  have hd : c * quantumDimension k g.hom = 1 * quantumDimension k g.hom := by
    calc
      _ = quantumDimension k (c • g.hom) := (map_smul (quantumDimensionLinear k _) c g.hom).symm
      _ = _ := by rw [hf,h,one_mul]
  simpa [mul_right_cancel₀ (simple_quantumDimension_ne_zero k g) hd] using hf.symm

/-- Trace one determines a comparison with the double dual on a simple object. -/
theorem simpleLift_eq_of_trace_one {X : C} [Simple X] (f g : X ≅ (doubleDual C).obj X)
    (hf : quantumDimension k f.hom = 1) (hg : quantumDimension k g.hom = 1) : f.hom = g.hom :=
  simpleLift_eq_of_trace_eq k f g (hf.trans hg.symm)

end CatLib.FusionCenter
