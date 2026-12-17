/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import Mathlib.Algebra.MonoidAlgebra.Opposite

/-! # Examples and variants of based rings -/

@[expose] public section

noncomputable section

open scoped Classical
namespace CatLib

/-- The group elements give a positive integral basis for `ℤ[G]`, with one nonzero
coefficient in each basis product. -/
def groupRingBasis (G : Type*) [Group G] : PositiveBasis G (MonoidAlgebra ℤ G) where
  basis := MonoidAlgebra.basis G ℤ
  mul_nonneg i j k := by
    change 0 ≤ ((MonoidAlgebra.single i (1 : ℤ) * MonoidAlgebra.single j 1).coeff k)
    simp [MonoidAlgebra.single_mul_single, Finsupp.single_apply]
    split <;> decide
  one_nonneg i := by
    change 0 ≤ (1 : MonoidAlgebra ℤ G).coeff i
    simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    split <;> decide

/-- Inversion sends the group ring to its opposite ring. -/
def groupRingAnti (G : Type*) [Group G] : MonoidAlgebra ℤ G ≃+* (MonoidAlgebra ℤ G)ᵐᵒᵖ :=
  (MonoidAlgebra.mapDomainRingEquiv ℤ (MulEquiv.inv' G)).trans
    ((MonoidAlgebra.mapRingEquiv Gᵐᵒᵖ (RingEquiv.toOpposite ℤ)).trans MonoidAlgebra.opRingEquiv.symm)

/-- In the group-ring example of 3.1.9(ii), the basis dual to `g` is `g⁻¹`. -/
def groupRingBased (G : Type*) [Group G] : BasedRingData G (MonoidAlgebra ℤ G) where
  toPositiveBasis := groupRingBasis G
  dual := Equiv.inv G
  dual_involutive := inv_involutive
  anti := groupRingAnti G
  anti_basis i := by
    simp [groupRingBasis, groupRingAnti, MulEquiv.inv']
  tau_mul i j := by
    have h : (groupRingBasis G).basis i * (groupRingBasis G).basis j =
        (groupRingBasis G).basis (i * j) := by simp [groupRingBasis, MonoidAlgebra.single_mul_single]
    rw [h, PositiveBasis.tau_basis]
    change (if (1 : MonoidAlgebra ℤ G).coeff (i * j) = 0 then 0 else 1) =
      (if i = j⁻¹ then (1 : ℤ) else 0)
    simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm, mul_eq_one_iff_eq_inv]

/-- The distinguished basis of the integral group ring of a finite group is a fusion basis. -/
theorem groupRing_isFusion (G : Type*) [Group G] [Finite G] : (groupRingBased G).IsFusion :=
  ⟨inferInstanceAs (Finite G), 1, rfl⟩

variable {ι A M κ : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- A positive integral basis on an `A`-module `M` records a nonnegative action matrix
for every vector of the specified positive ring basis `B`. -/
structure PositiveModuleBasis (B : PositiveBasis ι A) (κ M : Type*) [AddCommGroup M] [Module A M] where
  /-- Integral basis of the underlying abelian group. -/
  basis : Module.Basis κ ℤ M
  /-- Multiplying a basis vector by a ring basis vector gives a nonnegative combination. -/
  smul_nonneg : ∀ i j k, 0 ≤ basis.repr (B.basis i • basis j) k

/-- Irreducibility in the positive basis means no nonempty proper subset is stable under
the supports of all the action matrices. -/
def PositiveModuleBasis.IsIrreducible {B : PositiveBasis ι A} (N : PositiveModuleBasis B κ M) : Prop :=
  ∀ s : Set κ, s.Nonempty → (∀ i j, j ∈ s → ∀ k, N.basis.repr (B.basis i • N.basis j) k ≠ 0 →
    k ∈ s) → s = Set.univ

/-- A positive trace on a complex star algebra is tracial, intertwines conjugation,
and takes positive real values on `x * star x` for nonzero `x` (§3.7). -/
def IsPositiveTrace {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (t : A →ₗ[ℂ] ℂ) : Prop :=
  (∀ x y, t (x * y) = t (y * x)) ∧ (∀ x, t (star x) = star (t x)) ∧
    ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ t (x * star x) = (r : ℂ)

end CatLib
