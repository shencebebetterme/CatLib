/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:23:44 +08:00
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.BraidedAutoequivalence

public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.Modular.DataEquiv
public import CatLib.TensorCategory.GaussSum
public import CatLib.Modular.MignardSchauenburg.Families

/-! # Ribbon traces and unnormalized modular data across the two conventions

The comparison works with arbitrary choices of representatives of simple
classes. It does not require a strict category, a pivotal normalization of S,
or preservation of a chosen list of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory FusionCenter BraidedFusionTrace
open scoped Classical

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
  [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}

theorem positive_iff (r : RibbonStructure C) :
    CatLib.TensorCategory.IsPositiveTwist (RingHom.id ℂ) r.θ ↔ PositiveRibbon r := by
  rw [positiveRibbon_iff]
  constructor
  · intro h i
    obtain ⟨x, hx, e⟩ := h.2 i
    rw [RingHom.id_apply, dimension] at e
    exact ⟨x, hx, e⟩
  · intro h
    refine ⟨⟨AdmitsFusion.ofExisting ℂ C, r.isRibbonTwist⟩, ?_⟩
    intro i
    rw [RingHom.id_apply, dimension]
    exact h i

theorem sameData (hr : PositiveRibbon r) (hs : PositiveRibbon s) (hm : s.IsModular ℂ)
    (h : CatLib.TensorCategory.HaveSameModularData ℂ r.θ s.θ) : Nonempty (ModularDataEquiv ℂ r s) := by
  obtain ⟨_, _, f, a, b⟩ := h
  refine ⟨ModularDataEquiv.ofPositive hr hs hm f ?_ ?_⟩
  · intro i j
    rw [← entry, ← entry, a]
  · intro i
    rw [← twist, ← twist, b]

end CatLib.QuantumTopology
