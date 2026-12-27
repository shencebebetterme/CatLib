/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:16:29 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Basic
public import CatLib.TensorCategory.Pivotal.DimensionCriterion

/-!
# Crossed actions preserve every pivot

In a nonempty homogeneous component, crossing with any simple object
identifies the pivotal dimensions of an object and its translate. This
detects pivotality of the action without a sphericity assumption.

This argument addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (b : CrossedBraiding γ) (p : PivotalStructure C)
include b

/-- Translation by a degree in the support preserves every pivotal dimension. -/
theorem scalarDim_act_of_degree (i : SimpleClass C) (Y : C) :
    p.scalarDim k ((act C (γ.degree i)).obj Y) = p.scalarDim k Y := by
  have e := p.scalarDim_iso k (b.cross ((γ.component_simple_rep _ i).mpr rfl) Y)
  rw [p.scalarDim_tensor, p.scalarDim_tensor, mul_comm (p.scalarDim k i.rep)] at e
  exact mul_right_cancel₀ (FusionCenter.simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep)) e.symm

/-- A faithful crossed action is pivotal for any chosen pivot. -/
theorem preservesPivot (hf : γ.IsFaithful) (g : G) :
    FusionCenter.PivotalPair.Preserves (act C g) p p := by
  obtain ⟨i, rfl⟩ := hf g
  exact (FusionCenter.PivotalPair.preserves_iff_scalarDim k p p _).mpr
    (fun X _ => b.scalarDim_act_of_degree p i X)

end CatLib.CrossedBraiding
