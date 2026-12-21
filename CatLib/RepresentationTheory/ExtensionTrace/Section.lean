/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:26:57 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Decomposition

/-! # Linear sections suffice for lifting simple blocks -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A I : Type*} [Field k] [Ring A] [Algebra k A] [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, A →ₐ[k] End k (V i))

variable (surj : ∀ t : ∀ i, End k (V i), ∃ a : A, ∀ i, ρ i a = t i)
    (ker : ∀ a : A, a ∈ Ring.jacobson A ↔ ∀ i, ρ i a = 0)

include surj ker in
theorem exists_lifts : Nonempty (Lifts ρ) := by
  let q : A →ₗ[k] (∀ i, End k (V i)) := LinearMap.pi fun i => (ρ i).toLinearMap
  have h : Function.Surjective q := by
    intro t
    obtain ⟨a,ha⟩ := surj t
    exact ⟨a,funext ha⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let b (i) := s ∘ₗ LinearMap.single k (fun j => End k (V j)) i
  have e (i j) (t : End k (V i)) : ρ j (b i t) = (Pi.single i t : ∀ j, End k (V j)) j :=
    congrFun (LinearMap.congr_fun hs (Pi.single i t)) j
  have eq (i t) : ρ i (b i t) = t := (e i i t).trans (Pi.single_eq_same _ _)
  have ne {j i} (h : j ≠ i) (t) : ρ j (b i t) = 0 := (e i j t).trans (Pi.single_eq_of_ne h _)
  refine ⟨⟨fun i => ⟨b i,eq i,?_,?_,fun x hx => (ker x).mp hx i⟩,
    fun h => ne h,?_⟩⟩
  · intro a t
    apply (ker _).mpr
    intro j
    rw [map_sub,map_mul]
    by_cases h : j = i
    · subst j; rw [eq,eq,sub_self]
    rw [ne h,ne h,mul_zero,sub_self]
  · intro t a
    apply (ker _).mpr
    intro j
    rw [map_sub,map_mul]
    by_cases h : j = i
    · subst j; rw [eq,eq,sub_self]
    rw [ne h,ne h,zero_mul,sub_self]
  apply (ker _).mpr
  intro j
  change ρ j (1 - ∑ i, b i 1) = 0
  rw [map_sub,map_one,map_sum,Finset.sum_eq_single j]
  · rw [eq,sub_self]
  · exact fun i _ h => ne (Ne.symm h) _
  · simp

end CatLib.ExtensionTrace
