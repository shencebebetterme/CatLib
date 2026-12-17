/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:55 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.MinimalPairing
public import CatLib.RepresentationTheory.Projective.CliffordModule
public import CatLib.RepresentationTheory.Projective.AbelianCriterion

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Small projective constituents on minimal abelian normal subgroups

If the scalar commutator is nondegenerate, distinct elements give linearly
independent operators in any nonzero projective module. A constituent
whose squared dimension is strictly smaller than the subgroup order
therefore comes from a symmetric multiplier. Its operators commute
and irreducibility makes them scalar.
-/

public section
namespace CatLib.ProjectiveRep.Clifford

open Module

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    [Nontrivial M] [FiniteDimensional k M] {ψ : G → G → kˣ}

/-- The dimension bound for an arbitrary family of projective operators
of an abelian subgroup. Joint eigenvectors of conjugation distinguish
the operators when the commutator pairing separates points. -/
theorem card_le_degree_sq_of_separates (A : Subgroup G) [Finite A] [IsMulCommutative A]
    (ρ : A → End k M) (unit : ρ 1 = 1)
    (mul : ∀ a b : A, ρ a * ρ b = (ψ a b : k) • ρ (a*b))
    (sep : ∀ i j : A, i ≠ j → ∃ a : A, commutatorScalar ψ a i ≠ commutatorScalar ψ a j) :
    Nat.card A ≤ finrank k M ^ 2 := by
  let := Fintype.ofFinite A
  let T (a : A) : End k (End k M) :=
    (LinearMap.mulRight k (ρ a⁻¹)).comp (LinearMap.mulLeft k (ρ a))
  let μ (a i : A) := (commutatorScalar ψ a i : k) * (ψ a a⁻¹ : k)
  have nz (a : A) : ρ a ≠ 0 := by
    intro h
    have e := mul a a⁻¹
    rw [h, zero_mul, mul_inv_cancel, unit] at e
    exact smul_ne_zero (ψ _ _).ne_zero one_ne_zero e.symm
  have eig (a i : A) : T a (ρ i) = μ a i • ρ i := by
    have eq : ρ a * ρ i = (commutatorScalar ψ a i : k) • (ρ i * ρ a) := by
      rw [mul, mul, mul_comm' i a, smul_smul]
      simp [commutatorScalar]
    change ρ a * ρ i * ρ a⁻¹ = _
    rw [eq, smul_mul_assoc, mul_assoc, mul, mul_inv_cancel, unit, mul_smul_comm,
      mul_one, smul_smul]
    rfl
  have li : LinearIndependent k ρ := by
    apply independent_of_joint_eigenvectors ρ nz T μ eig
    intro i j ne
    obtain ⟨a, h⟩ := sep i j ne
    exact ⟨a, fun e => h (Units.ext (mul_right_cancel₀ (ψ a a⁻¹).ne_zero e))⟩
  simpa only [Nat.card_eq_fintype_card, Module.finrank_linearMap, sq] using
    li.fintype_card_le_finrank

/-- An irreducible projective constituent of a minimal abelian normal
subgroup acts by scalars whenever the squared dimension is smaller
than the subgroup order. -/
theorem minimal_scalar [Finite G] [IsAlgClosed k] (X : ProjectiveRep ψ) [Nontrivial X.V]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (ρ : A → End k M) (unit : ρ 1 = 1)
    (mul : ∀ a b : A, ρ a * ρ b = (ψ a b : k) • ρ (a*b))
    (irr : ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (lt : finrank k M ^ 2 < Nat.card A) : ∀ a, ∃ c : k, ρ a = c • 1 := by
  have sym := (X.minimal_pairing A minimal).resolve_right fun sep =>
    lt.not_ge (card_le_degree_sq_of_separates A ρ unit mul sep)
  intro a
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (ρ a)
  have stable (x : M) (hx : x ∈ (ρ a).eigenspace c) (b : A) :
      ρ b x ∈ (ρ a).eigenspace c := by
    have e : ρ a * ρ b = ρ b * ρ a := by rw [mul, mul, sym a b, mul_comm' a b]
    rw [End.mem_eigenspace_iff, ← End.mul_apply, e, End.mul_apply,
      End.mem_eigenspace_iff.mp hx, map_smul]
  have full := (irr _ stable).resolve_left hc
  refine ⟨c, LinearMap.ext fun x => End.mem_eigenspace_iff.mp ?_⟩
  exact full.ge (Submodule.mem_top : x ∈ (⊤ : Submodule k M))

end CatLib.ProjectiveRep.Clifford
