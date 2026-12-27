/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:02:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberPairing
public import CatLib.FusionCategory.Witt.CenterPositivityTrace
public import CatLib.TensorCategory.Ribbon.SMatrix

/-! # Trace tests for connected étale algebras

The Casimir element of a separable algebra computes its Drinfeld trace.
For the ribbon dimension, the corresponding trace test detects exactly
whether the twist is trivial on the algebra.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

section Trace
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
include h

/-- The Drinfeld trace on a connected étale algebra never vanishes. -/
theorem IsConnectedEtaleAlgebraObject.drinfeldTrace_ne_zero :
    (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0 := by
  open Frobenius.FiberPairing in
  obtain ⟨t, ht⟩ := exists_retraction k h
  let := h.1.1
  let := Frobenius.FiberPairing.perfect k h t ht
  let := FusionCategory.simpleUnit (C := C) k
  obtain ⟨a, ha, eq⟩ := Frobenius.FiberPairing.cup_mul k h t ht
  rw [← FrobeniusPairing.casimir_trace t]
  change Frobenius.FiberPairing.cup k h t ht ≫ μ[A] ≫ t ≠ 0
  rw [← Category.assoc, eq, Linear.smul_comp, ht]
  exact smul_ne_zero ha (id_nonzero _)

/-- Shen, Lemma 7.1. Multiplicativity alone suffices for the trace test. -/
theorem IsConnectedEtaleAlgebraObject.ribbonTrace_ne_zero_iff (r : RibbonStructure C)
    (u : A ⟶ A) (hu : μ[A] ≫ u = (u ⊗ₘ u) ≫ μ[A]) :
    ribbonTrace k r A u ≠ 0 ↔ u ≫ r.θ.hom.app A = 𝟙 A := by
  let := h.1.1
  let := RightModules.simple_regular_of_finrank_one k A
    (RightModules.semisimple_of_fusion k h.1.2 _) h.2
  change (TensorCategory.unitEndEquiv C k).symm
    (leftQuantumTrace (u ≫ r.θ.hom.app A ≫ (drinfeldIso A).hom)) ≠ 0 ↔ _
  rw [← Category.assoc, map_ne_zero_iff _ (AlgEquiv.injective _)]
  constructor
  · intro n
    apply FrobeniusPairing.eq_id_of_drinfeldTrace_ne_zero k
    · rw [← Category.assoc, hu, Category.assoc, r.toBraidingTwist.mul_hom,
        ← Category.assoc, tensorHom_comp_tensorHom]
    · exact fun e => n (End.ext e)
  · intro e
    rw [e, Category.id_comp]
    exact fun z => h.drinfeldTrace_ne_zero (congrArg End.asHom z)

/-- The ribbon dimension of a twist-free connected étale algebra is nonzero. -/
theorem IsConnectedEtaleAlgebraObject.pivotalDimension_ne_zero (r : RibbonStructure C)
    (ht : r.θ.hom.app A = 𝟙 A) : pivotalDimension k r.toBraidingTwist.toPivotal A ≠ 0 := by
  rw [← ribbonTrace_id_eq_pivotalDimension, h.ribbonTrace_ne_zero_iff r (𝟙 A) (by simp)]
  simp [ht]

end Trace
end CatLib
