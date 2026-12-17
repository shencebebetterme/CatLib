/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:05:52 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticPrime
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Detecting prime divisors of the symplectic index by traces

A symplectic matrix and its inverse have equal trace. A p-element
violating this identity cannot fix a coset of a symplectic subgroup,
so p divides the index.
-/

public section
namespace CatLib.SymplecticPrime

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {ι ν F : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Field F]

theorem trace_reindex (e : ι ≃ ν) (A : Matrix ι ι F) :
    trace (reindexAlgEquiv F F e A) = trace A := by
  exact Equiv.sum_comp e.symm (fun i => A i i)

theorem trace_inv (A : symplecticGroup ι F) :
    trace (A⁻¹ : symplecticGroup ι F).val = trace A.val := by
  rw [SymplecticGroup.coe_inv, trace_mul_cycle, Matrix.mul_neg, J_squared, neg_neg,
    Matrix.one_mul, trace_transpose]

/-- The image of the symplectic group after a choice of indexing. -/
noncomputable def linearInclusion (e : ι ⊕ ι ≃ ν) (F : Type*) [Field F] :
    symplecticGroup ι F →* GL ν F :=
  ((reindexAlgEquiv F F e).toMonoidHom.comp (symplecticGroup ι F).subtype).toHomUnits

theorem linearInclusion_injective (e : ι ⊕ ι ≃ ν) :
    Function.Injective (linearInclusion e F) :=
  fun _ _ h => Subtype.ext ((reindexAlgEquiv F F e).injective (congrArg Units.val h))

theorem trace_image_inverse (e : ι ⊕ ι ≃ ν) {g : GL ν F}
    (mem : g ∈ (linearInclusion e F).range) : trace g.val = trace (g⁻¹).val := by
  obtain ⟨A,rfl⟩ := mem
  rw [← map_inv]
  change trace (reindexAlgEquiv F F e A.val) =
    trace (reindexAlgEquiv F F e (A⁻¹ : symplecticGroup ι F).val)
  rw [trace_reindex, trace_reindex, trace_inv]

/-- A trace obstruction to containment in a conjugate. -/
theorem dvd_index_of_trace_ne (H : Subgroup (GL ν F))
    (sym : ∀ g ∈ H, trace g.val = trace (g⁻¹).val) {p : ℕ} (hp : p.Prime)
    (g : GL ν F) (pow : g^p = 1) (ne : trace g.val ≠ trace (g⁻¹).val) : p ∣ H.index := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : g ≠ 1 := by rintro rfl; exact ne (by simp)
  have pg : IsPGroup p (zpowers g) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, orderOf_eq_prime pow nz, pow_one])
  by_contra cop
  obtain ⟨x,hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card ((GL ν F) ⧸ H) cop
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective x
  have fix := (MulAction.mem_fixedPoints.mp hx (⟨g,mem_zpowers g⟩ : zpowers g)).symm
  have h : t⁻¹ * (g*t) ∈ H := QuotientGroup.eq.mp fix
  rw [← mul_assoc] at h
  have eq := sym _ h
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc] at eq
  simp only [Units.val_mul, trace_units_conj'] at eq
  exact ne eq

end CatLib.SymplecticPrime
