/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:58 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.NumberTheory.NumberField.Basic

/-! # A scalar in an algebraically closed field of characteristic zero with finitely many conjugates

Translating a transcendence basis by natural numbers gives infinitely
many different conjugates of any transcendental entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open MvPolynomial

private def shiftAll (K ι : Type*) [Field K] (m : ℕ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + (m : MvPolynomial ι K))
    (aeval fun i => X i - (m : MvPolynomial ι K))
    (by ext i; simp) (by ext i; simp)

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
private theorem translate {K : Type*} [Field K] [Algebra K k] {z : k}
    (hz : Transcendental K z) (m : ℕ) :
    ∃ σ : k ≃ₐ[K] k, σ z = z + m := by
  classical
  have h : AlgebraicIndepOn K id ({z} : Set k) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff ⟨z,rfl⟩]
    exact hz
  obtain ⟨s,sub,hs⟩ := exists_isTranscendenceBasis_superset h
  let i : s := ⟨z,sub rfl⟩
  let v : s → k := Subtype.val
  let R := Algebra.adjoin K (Set.range v)
  let : IsAlgClosure R k := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s K ≃ₐ[K] R := hs.1.aevalEquiv
  let f := e.symm.trans ((shiftAll K s m).trans e)
  let σ := IsAlgClosure.equivOfEquiv k k f.toRingEquiv
  have comm (r : R) : σ (algebraMap R k r) = algebraMap R k (f r) :=
    IsAlgClosure.equivOfEquiv_algebraMap k k f.toRingEquiv r
  refine ⟨{ σ with commutes' := fun a => ?_ },?_⟩
  · change σ (algebraMap K k a) = _
    rw [IsScalarTower.algebraMap_apply K R k, comm, f.commutes]
  · have ez : algebraMap R k (e (X i)) = z := by
      change algebraMap R k (hs.1.aevalEquiv (X i)) = _
      rw [hs.1.algebraMap_aevalEquiv,aeval_X]
    have step : f (e (X i)) = e (X i) + m := by
      change e (shiftAll K s m (e.symm (e (X i)))) = _
      rw [e.symm_apply_apply]
      simp [shiftAll]
    change σ z = _
    rw [← ez, comm, step, map_add, map_natCast]

theorem algebraic_of_finite_conjugates (K : Type*) [Field K] [Algebra K k]
    (z : k) (h : (Set.range fun σ : k ≃ₐ[K] k => σ z).Finite) :
    IsAlgebraic K z := by
  by_contra ht
  have hsub : Set.range (fun m : ℕ => z + ↑m) ⊆ Set.range (fun σ : k ≃ₐ[K] k => σ z) := by
    rintro _ ⟨m,rfl⟩
    exact translate ht m
  exact (Set.infinite_range_of_injective (show Function.Injective (fun m : ℕ => z + ↑m)
    from fun _ _ eq => Nat.cast_injective (add_left_cancel eq))) (h.subset hsub)

/-- A complex number whose conjugates stay in a bounded set is algebraic. -/
theorem algebraic_of_bounded_conjugates (z : ℂ) (M : ℝ)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ z‖ ≤ M) : IsAlgebraic ℚ z := by
  by_contra ht
  obtain ⟨m,hm⟩ := exists_nat_gt (M + ‖z‖)
  obtain ⟨σ,eq⟩ := translate ht m
  have le := (norm_sub_le (σ z) z).trans (add_le_add_left (h σ) ‖z‖)
  rw [eq,add_sub_cancel_left,Complex.norm_natCast] at le
  exact hm.not_ge le

end CatLib.Frobenius.ColoredBraid
