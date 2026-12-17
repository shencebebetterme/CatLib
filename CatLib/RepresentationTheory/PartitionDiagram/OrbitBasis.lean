/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:09:07 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Category
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.WellFounded

/-! # The orbit basis for partition diagrams

A diagram imposes equality within a block. An orbit specifies *all*
equalities, including the requirement that distinct blocks have distinct
colors. Passing between these conventions is triangular for refinement.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {k : Type*} [Field k] {U K : Type*}

/-- Two colorings have the same equality pattern exactly when they are
related by renaming colors. -/
theorem ker_eq_iff_perm [Finite U] (x y : U → K) :
    Setoid.ker x = Setoid.ker y ↔ ∃ e : Equiv.Perm K, ∀ i, e (x i) = y i := by
  constructor
  · intro h
    let f := Quotient.lift x (s := Setoid.ker x) (fun _ _ h => h)
    let g := Quotient.lift y (s := Setoid.ker x) (by
      intro i j r
      exact (show (Setoid.ker y).r i j by rw [← h]; exact r))
    have hf : Function.Injective f := by
      intro i j
      induction i, j using Quotient.inductionOn₂
      intro r
      exact Quotient.sound r
    have hg : Function.Injective g := by
      intro i j
      induction i, j using Quotient.inductionOn₂ with
      | _ i j =>
        intro r
        apply Quotient.sound
        rw [h]
        exact r
    let := Fintype.ofFinite U
    obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    exact ⟨e, fun i => he (Quotient.mk _ i)⟩
  · rintro ⟨e, he⟩
    refine Setoid.ext fun i j => ?_
    change (x i = x j) ↔ (y i = y j)
    rw [← he i, ← he j, e.injective.eq_iff]

variable (k U) [Finite U]

instance finiteSetoid : Finite (Setoid U) := by
  let := Fintype.ofFinite U
  exact Finite.of_injective (fun S : Setoid U => S.r) (by
    intro p q h
    exact Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))

/-- The coefficient of an exact equality pattern after specialization. -/
def pattern : (Setoid U →₀ k) →ₗ[k] (Setoid U → k) :=
  Finsupp.linearCombination k fun P S => if P ≤ S then 1 else 0

theorem pattern_injective : Function.Injective (pattern k U) := by
  apply (injective_iff_map_eq_zero _).2
  intro f h
  ext P
  by_contra bad
  have ne : (↑f.support : Set (Setoid U)).Nonempty := ⟨P,Finsupp.mem_support_iff.mpr bad⟩
  obtain ⟨S, hs, minimal⟩ := wellFounded_lt.has_min _ ne
  have val := congrFun h S
  simp only [pattern, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, Pi.zero_apply] at val
  rw [Finset.sum_eq_single_of_mem S hs] at val
  · exact (Finsupp.mem_support_iff.mp hs) (by simpa using val)
  · intro T ht hne
    have hn : ¬ T ≤ S := fun h => minimal T ht (lt_of_le_of_ne h hne)
    simp [hn]

/-- The inverse sends a point mass to the corresponding orbit diagram. -/
def orbitEquiv : (Setoid U →₀ k) ≃ₗ[k] (Setoid U → k) := by
  let := Fintype.ofFinite (Setoid U)
  have dim := (Finsupp.linearEquivFunOnFinite k k (Setoid U)).finrank_eq
  exact LinearEquiv.ofBijective (pattern k U) ⟨pattern_injective k U,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (pattern_injective k U)⟩

variable {U}

def orbit (P : Setoid U) : Setoid U →₀ k := (orbitEquiv k U).symm (Pi.single P 1)

@[simp] theorem pattern_orbit (P : Setoid U) :
    pattern k U (orbit k P) = Pi.single P 1 := (orbitEquiv k U).apply_symm_apply _

theorem orbit_ne_zero (P : Setoid U) : orbit k P ≠ 0 := by
  intro h
  have e := congrFun (pattern_orbit k P) P
  simp [h] at e

end CatLib.PartitionDiagram
