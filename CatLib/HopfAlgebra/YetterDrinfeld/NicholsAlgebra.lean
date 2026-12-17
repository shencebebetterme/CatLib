/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:45:37 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.NicholsCoproductIdeal
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.Congruence.Hom

/-! # The Nichols quotient (EGNO 8.25.11)

The input is the braided Hopf structure on the tensor algebra. Its largest graded
Hopf ideal in degrees two and above defines a quotient algebra. Every quotient
by another such ideal maps onto this one by a map fixing the generating space.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld
open scoped TensorProduct

variable {k K V : Type*} [Field k] [Ring K] [HopfAlgebra k K] [AddCommGroup V] [Module k V]
local notation "T" => TensorAlgebra k V
local notation "pieces" => (fun n : ℕ => LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] T) ^ n)

variable [Coalgebra k (TensorAlgebra k V)] (H : BraidedHopfAlgebra k K (TensorAlgebra k V))

namespace BraidedHopfAlgebra

/-- Graded braided Hopf ideals which leave degree zero and degree one untouched. -/
def IsNicholsCandidate (I : Submodule k T) : Prop :=
  IsGradedHopfIdeal (GradedAlgebra.proj pieces) H.antipode H.action H.coaction.coact I ∧
    I ≤ tensorDegreesGeTwo k V

/-- The sum of all the eligible graded Hopf ideals. -/
def nicholsIdeal : Submodule k T :=
  IsGradedHopfIdeal.largest (GradedAlgebra.proj pieces) H.antipode H.action H.coaction.coact
    (tensorDegreesGeTwo k V)

theorem nicholsIdeal_isGreatest :
    IsGreatest {I | H.IsNicholsCandidate I} H.nicholsIdeal :=
  IsGradedHopfIdeal.largest_isGreatest _

theorem nicholsIdeal_candidate : H.IsNicholsCandidate H.nicholsIdeal :=
  H.nicholsIdeal_isGreatest.1

variable {H} {I : Submodule k (TensorAlgebra k V)}

/-- Regard a candidate as an ordinary two-sided ideal of the tensor algebra. -/
def IsNicholsCandidate.ideal (h : H.IsNicholsCandidate I) : TwoSidedIdeal T :=
  TwoSidedIdeal.mk' (I : Set T) I.zero_mem
    (fun {_ _} hx hy => I.add_mem hx hy) (fun {_} hx => I.neg_mem hx)
    (fun {x _} hy => h.1.mul_left x hy) (fun {_ y} hx => h.1.mul_right y hx)

variable (H)

/-- The underlying algebra of the Nichols algebra, formed using the braided Hopf
structure of the tensor algebra, not the ordinary symmetric coproduct. -/
abbrev NicholsAlgebra := (H.nicholsIdeal_candidate).ideal.ringCon.Quotient

/-- Quotient map from the tensor algebra onto the Nichols algebra. -/
def nicholsProjection : T →ₐ[k] H.NicholsAlgebra :=
  (H.nicholsIdeal_candidate).ideal.ringCon.mkₐ k

theorem nicholsProjection_surjective : Function.Surjective H.nicholsProjection :=
  (H.nicholsIdeal_candidate).ideal.ringCon.mk'_surjective

theorem nicholsProjection_eq_iff (x y : T) :
    H.nicholsProjection x = H.nicholsProjection y ↔ x - y ∈ H.nicholsIdeal :=
  (H.nicholsIdeal_candidate).ideal.ringCon.eq

/-- The quotient is faithful on the generating space, since every relation has
tensor degree at least two. -/
theorem nicholsProjection_ι_injective :
    Function.Injective (fun x : V => H.nicholsProjection (TensorAlgebra.ι k x)) := by
  intro x y h
  have hker : tensorDegreesGeTwo k V ≤ LinearMap.ker (GradedAlgebra.proj pieces 1) := by
    refine iSup_le fun n z hz => ?_
    rw [LinearMap.mem_ker, GradedAlgebra.proj_apply]
    exact DirectSum.decompose_of_mem_ne pieces hz (by omega : n + 2 ≠ 1)
  have hp := hker (H.nicholsIdeal_candidate.2 ((H.nicholsProjection_eq_iff _ _).mp h))
  rw [LinearMap.mem_ker, GradedAlgebra.proj_apply, ← map_sub] at hp
  have hmem : TensorAlgebra.ι k (x - y) ∈ pieces 1 := by
    simpa only [pow_one] using LinearMap.mem_range_self (TensorAlgebra.ι k) (x - y)
  rw [DirectSum.decompose_of_mem_same pieces hmem, TensorAlgebra.ι_eq_zero_iff] at hp
  exact sub_eq_zero.mp hp

/-- Every candidate quotient surjects onto the Nichols algebra by the map
induced by the identity on the tensor algebra. -/
def toNichols (h : H.IsNicholsCandidate I) :
    h.ideal.ringCon.Quotient →ₐ[k] H.NicholsAlgebra :=
  h.ideal.ringCon.liftₐ H.nicholsProjection (fun x y hxy =>
    (H.nicholsProjection_eq_iff x y).mpr (H.nicholsIdeal_isGreatest.2 h hxy))

@[simp] theorem toNichols_apply (h : H.IsNicholsCandidate I) (x : T) :
    H.toNichols h (h.ideal.ringCon.mk' x) = H.nicholsProjection x := rfl

theorem toNichols_surjective (h : H.IsNicholsCandidate I) :
    Function.Surjective (H.toNichols h) := by
  intro y
  obtain ⟨x, rfl⟩ := H.nicholsProjection_surjective y
  exact ⟨h.ideal.ringCon.mk' x, rfl⟩

/-- A single finite-dimensional candidate quotient proves finite-dimensionality
of the Nichols algebra. -/
theorem finiteDimensional_nicholsAlgebra (h : H.IsNicholsCandidate I)
    [FiniteDimensional k h.ideal.ringCon.Quotient] : FiniteDimensional k H.NicholsAlgebra :=
  FiniteDimensional.of_surjective (H.toNichols h).toLinearMap (H.toNichols_surjective h)
end BraidedHopfAlgebra
end CatLib.YetterDrinfeld
