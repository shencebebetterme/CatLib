/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:23:44 +08:00
-/
module

public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.Modular.DataEquiv
public import Canon.Lemmas.TensorCat.TwistScalar
public import Canon.TensorCat.GaussSum
public import Canon.TensorCat.SameModularData
public import CatLib.QuantumTopology.Braided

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

section Data
variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C)

theorem twist [IsAlgClosed k] (i : SimpleClass C) :
    TensorCat.twistScalar k r.θ (labels C i).out = twistScalar k r i := by
  rw [TensorCat.twistScalar_eq_of_iso k r.θ (labelIso C i), TensorCat.twistScalar,
    ← twistScalar_smul_id k r i]
  exact TensorCat.endScalar_smul_id k (id_nonzero i.rep) _

end Data

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
  [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}

theorem positive_iff (r : RibbonStructure C) :
    TensorCat.IsPositiveTwist (RingHom.id ℂ) r.θ ↔ PositiveRibbon r := by
  rw [positiveRibbon_iff]
  constructor
  · intro h i
    obtain ⟨x, hx, e⟩ := h.2 (labels C i)
    rw [RingHom.id_apply, dimension] at e
    exact ⟨x, hx, e⟩
  · intro h
    refine ⟨⟨isFusion ℂ C, isRibbon r⟩, ?_⟩
    intro a
    obtain ⟨i, rfl⟩ := (labels C).surjective a
    rw [RingHom.id_apply, dimension]
    exact h i

theorem sameData (hr : PositiveRibbon r) (hs : PositiveRibbon s) (hm : s.IsModular ℂ)
    (h : TensorCat.HaveSameModularData ℂ r.θ s.θ) : Nonempty (ModularDataEquiv ℂ r s) := by
  obtain ⟨_, _, f, a, b⟩ := h
  let e := ((labels C).trans f).trans (labels D).symm
  have he (i) : labels D (e i) = f (labels C i) := (labels D).apply_symm_apply _
  refine ⟨ModularDataEquiv.ofPositive hr hs hm e ?_ ?_⟩
  · intro i j
    rw [← entry, ← entry, he, he, a]
  · intro i
    rw [← twist, ← twist, he, b]

end CatLib.QuantumTopology
