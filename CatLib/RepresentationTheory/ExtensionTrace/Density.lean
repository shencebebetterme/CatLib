/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:25:59 +08:00
-/
module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi

/-! # Simultaneous density on pairwise inequivalent simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A I : Type*} [Field k] [Ring A] [Algebra k A] [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower k A (V i)]
    [∀ i, FiniteDimensional k (V i)] [∀ i, IsSimpleModule A (V i)] [IsAlgClosed k]

variable (k A V) (sep : ∀ i j, (V i ≃ₗ[A] V j) → i = j)
include sep in
theorem simultaneous (t : ∀ i, End k (V i)) :
    ∃ a : A, ∀ i, Algebra.lsmul k k (V i) a = t i := by
  let W := ∀ i, V i
  have comp (i j : I) (g : V i →ₗ[A] V j) (v : V i) :
      t j (g v) = g (t i v) := by
    by_cases e : i = j
    · subst j
      obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 g
      exact map_smul _ c v
    have : g = 0 := by
      by_contra ne
      exact e (sep i j (LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero ne)))
    rw [this,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  let f : End (End A W) W :=
    { toFun := fun x i => t i (x i)
      map_add' := fun x y => funext fun i => map_add _ _ _
      map_smul' := by
        intro a x
        funext j
        change t j (a x j) = a (fun i => t i (x i)) j
        let p : W →ₗ[A] V j := LinearMap.proj j
        change t j (p (a x)) = p (a _)
        conv_lhs => rw [← Finset.univ_sum_single x]
        conv_rhs => rw [← Finset.univ_sum_single (fun i => t i (x i))]
        rw [map_sum,map_sum,map_sum,map_sum,map_sum]
        exact Finset.sum_congr rfl fun i _ => comp i j (p ∘ₗ a ∘ₗ LinearMap.single A V i) (x i) }
  let := Module.Finite.of_restrictScalars_finite k (End A W) W
  obtain ⟨a,ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective f
  refine ⟨a,fun i => LinearMap.ext fun v => ?_⟩
  have h := congrFun (LinearMap.congr_fun ha (Pi.single i v)) i
  change a • (Pi.single i v : W) i = t i ((Pi.single i v : W) i) at h
  rw [Pi.single_eq_same] at h
  exact h

end CatLib.ExtensionTrace
