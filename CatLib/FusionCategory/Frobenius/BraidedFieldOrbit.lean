/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:58 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.NumberTheory.NumberField.Basic

/-! # A complex scalar with finitely many conjugates

Translating a transcendence basis by natural numbers gives infinitely
many different conjugates of any transcendental entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open MvPolynomial

private def shiftAll (K ι : Type) [Field K] (m : ℕ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + (m : MvPolynomial ι K))
    (aeval fun i => X i - (m : MvPolynomial ι K))
    (by ext i; simp) (by ext i; simp)

private theorem translate {K : Type} [Field K] [Algebra K ℂ] {z : ℂ}
    (hz : Transcendental K z) (m : ℕ) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ z = z + m := by
  classical
  have h : AlgebraicIndepOn K id ({z} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff ⟨z,rfl⟩]
    exact hz
  obtain ⟨s,sub,hs⟩ := exists_isTranscendenceBasis_superset h
  let i : s := ⟨z,sub rfl⟩
  let v : s → ℂ := Subtype.val
  let R := Algebra.adjoin K (Set.range v)
  let : IsAlgClosure R ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s K ≃ₐ[K] R := hs.1.aevalEquiv
  let f := e.symm.trans ((shiftAll K s m).trans e)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ f.toRingEquiv
  have comm (r : R) : σ (algebraMap R ℂ r) = algebraMap R ℂ (f r) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f.toRingEquiv r
  refine ⟨{ σ with commutes' := fun a => ?_ },?_⟩
  · change σ (algebraMap K ℂ a) = _
    rw [IsScalarTower.algebraMap_apply K R ℂ, comm, f.commutes]
  · have ez : algebraMap R ℂ (e (X i)) = z := by
      change algebraMap R ℂ (hs.1.aevalEquiv (X i)) = _
      rw [hs.1.algebraMap_aevalEquiv,aeval_X]
    have step : f (e (X i)) = e (X i) + m := by
      change e (shiftAll K s m (e.symm (e (X i)))) = _
      rw [e.symm_apply_apply]
      simp [shiftAll]
    change σ z = _
    rw [← ez, comm, step, map_add, map_natCast]

theorem algebraic_of_finite_conjugates (K : Type) [Field K] [Algebra K ℂ]
    (z : ℂ) (h : (Set.range fun σ : ℂ ≃ₐ[K] ℂ => σ z).Finite) :
    IsAlgebraic K z := by
  by_contra ht
  have hsub : Set.range (fun m : ℕ => z + ↑m) ⊆ Set.range (fun σ : ℂ ≃ₐ[K] ℂ => σ z) := by
    rintro _ ⟨m,rfl⟩
    exact translate ht m
  exact (Set.infinite_range_of_injective (show Function.Injective (fun m : ℕ => z + ↑m)
    from fun _ _ eq => Nat.cast_injective (add_left_cancel eq))) (h.subset hsub)

end CatLib.Frobenius.ColoredBraid
