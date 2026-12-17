/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:51:22 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeOrbit
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.Representations
public import CatLib.HopfAlgebra.Quantum.MinusculeSimple
public import CatLib.HopfAlgebra.Quantum.WeightAbelian

/-! # Simple minuscule modules at WZW parameters

At every level where the label belongs to the alcove, its minuscule
orbit affords a finite-dimensional simple module with integral weights.
The universal cyclic module maps onto it, proving nonvanishing of
the universal generator without assuming finiteness of the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k) (ha : a.IsMinuscule)

/-- The specialized representation, with one basis vector per orbit weight. -/
def minusculeRep : t.Representations k :=
  (a.minusculeOrbit ha).representation (t.quantumDatum k)

/-- Integral weight module with the unshifted orbit grading. -/
def minusculeModule : WeightModule (t.quantumDatum k) where
  obj := a.minusculeRep ha
  Index := a.Orbit
  p := (a.minusculeOrbit ha).weightBasis (t.quantumDatum k)

theorem graded_minuscule : t.graded k (a.minusculeRep ha) :=
  ⟨a.Orbit, ⟨(a.minusculeModule ha).p⟩⟩

theorem finrank_minuscule :
    Module.finrank ℂ (a.minusculeRep ha).V = Fintype.card a.Orbit :=
  Module.finrank_eq_card_basis (a.minusculeModule ha).p.basis

/-- The orbit point corresponding to the dominant weight. -/
def minusculeVector : (a.minusculeRep ha).V :=
  (a.minusculeModule ha).p.basis a.orbitTop

theorem minusculeVector_ne_zero : a.minusculeVector ha ≠ 0 :=
  (a.minusculeModule ha).p.basis.ne_zero _

theorem minusculeVector_highest : a.IsHighest (a.minusculeRep ha) (a.minusculeVector ha) :=
  (a.minusculeOrbit ha).highest (t.quantumDatum k) a.orbitTop a.val (a.minusculeOrbit_top ha)

theorem minusculeVector_cyclic (v : (a.minusculeRep ha).V) :
    ∃ r, (a.minusculeRep ha).ρ r (a.minusculeVector ha) = v :=
  (a.minusculeOrbit ha).cyclic (t.quantumDatum k) a.orbitTop
    (fun _ => a.orbit_induction) _ (a.minusculeVector_ne_zero ha) v

instance simple_minusculeRep : Simple (a.minusculeRep ha) :=
  (a.minusculeOrbit ha).simple (t.quantumDatum k) a.orbitTop (fun _ => a.orbit_induction)

instance simple_minusculeModule : Simple (a.minusculeModule ha) := by
  let : Simple ((WeightModule.forget _).obj (a.minusculeModule ha)) := a.simple_minusculeRep ha
  exact (WeightModule.forget _).simple_of_simple_obj _

/-- The canonical highest-vector map. -/
def minusculeProjection : a.highestQuotient ⟶ (a.minusculeRep ha).asModuleRep :=
  (a.highestHomEquiv (a.minusculeRep ha)).symm
    ⟨a.minusculeVector ha,a.minusculeVector_highest ha⟩

theorem minusculeProjection_surjective :
    Function.Surjective (ModuleRep.linear (a.minusculeProjection ha)).hom :=
  a.highestLift_surjective (a.minusculeVector_highest ha) (a.minusculeVector_cyclic ha)

include ha in
theorem highestVector_ne_zero_of_minuscule : a.highestVector ≠ 0 :=
  Lusztig.highestVector_ne_zero_of_target _ _ (a.minusculeVector_highest ha)
    (a.minusculeVector_ne_zero ha)

end CatLib.WZW.Weight
