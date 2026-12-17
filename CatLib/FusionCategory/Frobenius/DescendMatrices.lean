/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:53:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedDescent
public import CatLib.FusionCategory.Frobenius.ValuedOrbit

/-! # Descending integral mixed tensors

Lift each invertible matrix over an ultrapower to a family of invertible
matrices. Both inverse identities hold on a set in the ultrafilter.
For a finite tuple the integrality conditions then hold simultaneously
at a single index.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Filter PlacePermutation ValuedDescent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K L : Type*} [Field K] [Field L] {I S : Type*} {d : I → ℕ}
    {p q : S → I → ℕ} {ι : Type*} (U : Ultrafilter ι)

def mapGroup (e : K →+* L) (g : GroupTuple d K) : GroupTuple d L :=
  specializeGroup (e.comp (Pi.evalRingHom (fun _ : Unit => K) ())) (fun _ => g)

theorem map_act [Fintype I] (e : K →+* L) (g : GroupTuple d K) (x : Entry d p q → K) :
    e ∘ act p q g x = act p q (mapGroup e g) (e ∘ x) :=
  specialize_act (e.comp (Pi.evalRingHom (fun _ : Unit => K) ())) (fun _ => g) x

private theorem lift_matrix {r : ℕ} (M : Matrix (Fin r) (Fin r) (Ultra U K)) :
    ∃ A, specializeMatrix (quotient U) A = M := by
  choose f hf using fun i j => surj U (M i j)
  exact ⟨fun t => Matrix.of fun i j => f i j t, Matrix.ext fun i j => hf i j⟩

private theorem matrix_eq {r : ℕ} (A B : ι → Matrix (Fin r) (Fin r) K) :
    specializeMatrix (quotient U) A = specializeMatrix (quotient U) B ↔
      ∀ᶠ t in U, A t = B t := by
  constructor
  · intro h
    refine (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (quotient_eq U (x := fun t => A t i j) (y := fun t => B t i j)).mp
        (congrArg (fun m => m i j) h)).mono fun _ ht => Matrix.ext ht
  · intro h
    exact Matrix.ext fun i j => (quotient_eq U).mpr
      (h.mono fun t ht => congrArg (fun m => m i j) ht)

theorem lift_unit {r : ℕ} (g : Reynolds.GL r (Ultra U K)) :
    ∃ a, specializeUnit (quotient U) a = g := by
  obtain ⟨A, hA⟩ := lift_matrix U g.val
  obtain ⟨B, hB⟩ := lift_matrix U g.inv
  have h : ∀ᶠ t in U, A t * B t = 1 ∧ B t * A t = 1 := by
    apply Eventually.and
    · apply (matrix_eq U (fun t => A t * B t) (fun _ => 1)).mp
      rw [specialize_mul, hA, hB, g.val_inv, specialize_one]
    · apply (matrix_eq U (fun t => B t * A t) (fun _ => 1)).mp
      rw [specialize_mul, hA, hB, g.inv_val, specialize_one]
  let a (t : ι) : Reynolds.GL r K := if ht : A t * B t = 1 ∧ B t * A t = 1 then
      ⟨A t, B t, ht.1, ht.2⟩ else 1
  refine ⟨a, Units.ext ?_⟩
  change specializeMatrix (quotient U) (fun t => (a t).val) = _
  rw [← hA, matrix_eq]
  exact h.mono fun t ht => by simp [a, ht]

theorem lift_group (g : GroupTuple d (Ultra U K)) :
    ∃ a, specializeGroup (quotient U) a = g := by
  choose f hf using fun i => lift_unit U (g i)
  exact ⟨fun t i => f i t, funext hf⟩

theorem descend_basis [Fintype I] [Fintype S] {e : K →+* L}
    {V : ValuationSubring K} {W : ValuationSubring L} (h : Realizable e V W)
    {x : Entry d p q → K} (g : GroupTuple d L)
    (hg : ∀ z, act p q g (e ∘ x) z ∈ W) :
    ∃ a : GroupTuple d K, ∀ z, act p q a x z ∈ V := by
  obtain ⟨φ, he, hv⟩ := h.embed
  obtain ⟨a, ha⟩ := lift_group (large L) (mapGroup φ g)
  have hh : ∀ᶠ t in (large L : Filter (Finset L)), ∀ z, act p q (a t) x z ∈ V := by
    rw [eventually_all]
    intro z
    apply (quotient_mem (large L) (x := fun t => act p q (a t) x z)).mp
    have eq : (fun z => quotient (large L) (fun t => act p q (a t) x z)) =
        φ ∘ act p q g (e ∘ x) := by
      rw [specialize_act, ha, map_act]
      exact congrArg (act p q (mapGroup φ g)) (congrArg (fun f : K →+* _ => f ∘ x) he.symm)
    rw [congrFun eq z]
    exact (hv _).mpr (hg z)
  obtain ⟨t, ht⟩ := hh.exists
  exact ⟨a t, ht⟩

end CatLib.Frobenius.Reynolds
