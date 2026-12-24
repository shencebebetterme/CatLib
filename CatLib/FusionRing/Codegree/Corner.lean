/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:35:14 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Extension
public import CatLib.LinearAlgebra.CornerRepresentation

/-! # Formal codegrees of nonzero corners

The Schur element acts by the trace-defined formal codegree on each simple
module. Compressing this identity to a nonzero corner gives the same scalar
for the restricted representation whenever the corner basis is a dual-stable
subset of the original basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module BasedRingData CornerRepresentation
set_option backward.isDefEq.respectTransparency false

variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (ρ : A →+* End ℂ V)

theorem formal_eq_of_action {c : ℂ}
    (h : ∑ i, LinearMap.trace ℂ V (ρ (B.basis (B.dual i))) • ρ (B.basis i) = c • 1) :
    formal B ρ = c := by
  have t := congrArg (LinearMap.trace ℂ V) h
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_one] at t
  exact (div_eq_iff (Nat.cast_ne_zero.mpr finrank_pos.ne')).mpr t

/-- The trace formula is the eigenvalue of the Schur element, including
for based rings whose unit has several summands. -/
theorem schur_action
    (irr : ∀ U : Submodule ℂ V, (∀ i v, v ∈ U → ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∑ i, LinearMap.trace ℂ V (ρ (B.basis (B.dual i))) • ρ (B.basis i) =
      formal B ρ • 1 := by
  let := B.integralStar
  let := complexStarModule (A := A)
  have simple : SimpleAction (extend ρ) := fun U h => irr U fun i v hv => by
    rw [← extend_basis B ρ]
    exact h _ v hv
  obtain ⟨c,hc⟩ := simple.scalar _ _ (character_center (extend ρ) B.complexTrace_positive
    (schur_pair B ρ))
  simp only [schur, map_sum, map_smul, extend_basis] at hc
  rwa [formal_eq_of_action B ρ hc]

/-- A nonzero supported restriction has the same formal codegree.
No assumption about the other components of the based ring is required. -/
theorem formal_corner
    (irr : ∀ U : Submodule ℂ V, (∀ i v, v ∈ U → ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (p : End ℂ V) (hp : p * p = p) (ne : p ≠ 0)
    {J D : Type*} [Fintype J] [Ring D] (E : BasedRingData J D)
    (σ : D →+* End ℂ (LinearMap.range p)) (e : J ↪ I)
    (dual : ∀ j, e (E.dual j) = B.dual (e j))
    (onBasis : ∀ j, σ (E.basis j) = compress p (ρ (B.basis (e j))))
    (support : ∀ j, ρ (B.basis (e j)) * p = ρ (B.basis (e j)))
    (off : ∀ i, i ∉ Set.range e → compress p (ρ (B.basis i)) = 0) :
    formal E σ = formal B ρ := by
  let := nontrivial_range p ne
  apply formal_eq_of_action
  have a := congrArg (compress p) (schur_action B ρ irr)
  rw [map_sum, map_smul, compress_one p hp] at a
  refine Eq.trans ?_ a
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    rw [map_smul, off i hi, smul_zero]
  intro j
  rw [map_smul, onBasis, onBasis, trace_compress p (support _), dual]

end CatLib.Codegree
