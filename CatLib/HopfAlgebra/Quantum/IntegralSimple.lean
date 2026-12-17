/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:43:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralLimits
public import CatLib.HopfAlgebra.Quantum.RealizedSimple
import CatLib.HopfAlgebra.Quantum.MinusculeSimple

/-! # Forgetting the grading preserves simplicity

The weight projectors on a module with integral Cartan characters
come from elements of the algebra. Consequently every invariant
subspace is graded, and every nonzero vector of a simple graded
module is cyclic without any homogeneity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.HasIntegralWeights
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} {X Y : WeightModule D}

/-- An invariant linear subspace automatically inherits the grading. -/
def gradedSubmodule (hx : X.HasIntegralWeights) (S : Submodule k X.obj.V)
    (stable : ∀ r x, x ∈ S → X.obj.ρ r x ∈ S) : GradedSubmodule X where
  space := S
  action := stable
  graded a x h := by
    obtain ⟨r,hr⟩ := hx.projector a
    rw [← hr]
    exact stable r x h

theorem integral_submodule (hx : X.HasIntegralWeights) (S : Submodule k X.obj.V)
    (stable : ∀ r x, x ∈ S → X.obj.ρ r x ∈ S) :
    (hx.gradedSubmodule S stable).toWeightModule.HasIntegralWeights :=
  hx.of_mono (hx.gradedSubmodule S stable).inclusion

theorem iso_iff (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights) :
    Nonempty (X.obj ≅ Y.obj) ↔ Nonempty (X ≅ Y) :=
  ⟨fun ⟨e⟩ => ⟨isoMk e (hx.mem hy e.hom)⟩,
    fun ⟨e⟩ => ⟨(WeightModule.forget D).mapIso e⟩⟩

/-- Every nonzero vector of a simple integral module generates the underlying representation. -/
theorem cyclic [Simple X] (hx : X.HasIntegralWeights) (x : X.obj.V) (hne : x ≠ 0)
    (y : X.obj.V) : ∃ r, X.obj.ρ r x = y := by
  let S := hx.gradedSubmodule (LinearMap.range (X.obj.eval x)) (by
    rintro r z ⟨t,rfl⟩
    exact ⟨r*t, by rw [FiniteModuleRep.eval_apply, map_mul]; rfl⟩)
  have hx' : x ∈ S.space := ⟨1, by simp⟩
  have hy : y ∈ S.space := by rw [S.eq_top hx' hne]; trivial
  exact hy

theorem simple_obj [Simple X] (hx : X.HasIntegralWeights) : Simple X.obj := by
  have hn : ∃ x : X.obj.V, x ≠ 0 := by
    by_contra! h
    apply id_nonzero X
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext h)
  obtain ⟨x,hx'⟩ := hn
  exact X.obj.simple_of_cyclic x hx' hx.cyclic

end CatLib.QuantumGroup.Lusztig.WeightModule.HasIntegralWeights

namespace CatLib.QuantumGroup.Lusztig.Realizable
open CategoryTheory
variable {K ι : Type} [Field K] [CharZero K] {D : Datum K ι} {a : ι → ℕ}
  (h : Realizable D a) (hf : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)

theorem integralSimpleModule_integral : (h.integralSimpleModule hf).HasIntegralWeights :=
  (h.integralSimpleModule_highest hf).hasIntegralWeights hf

instance simple_obj_integralSimpleModule : Simple (h.integralSimpleModule hf).obj :=
  (h.integralSimpleModule_integral hf).simple_obj

end CatLib.QuantumGroup.Lusztig.Realizable
