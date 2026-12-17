/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:54:17 +08:00
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Character orthogonality for a lattice and its integral dual -/

@[expose] public section
namespace CatLib

open Module Complex
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem exp_period_iff (t : ℝ) :
    Complex.exp ((t : ℂ) * (2 * Real.pi * I)) = 1 ↔
      t ∈ (1 : Submodule ℤ ℝ) := by
  rw [Complex.exp_eq_one_iff, Submodule.mem_one]
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    exact_mod_cast (mul_right_cancel₀ hc hj).symm
  · rintro ⟨j, rfl⟩
    exact ⟨j, by simp⟩

/-- If the coroot lattice has basis `b` and `P` is its integral dual, the
exponential pairing against every weight is trivial precisely when `α/κ` lies
in the coroot lattice. Thus the annihilator at level `κ` is `κ Q∨`. -/
theorem levelPairing_annihilator {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (B : LinearMap.BilinForm ℝ V) (hn : B.Nondegenerate) (hs : B.IsSymm)
    (κ : ℝ) (α : V) :
    (∀ y ∈ B.dualSubmodule (Submodule.span ℤ (Set.range b)),
      Complex.exp ((B α y / κ : ℝ) * (2 * (Real.pi : ℂ) * I)) = 1) ↔
      κ⁻¹ • α ∈ Submodule.span ℤ (Set.range b) := by
  rw [← B.dualSubmodule_dualSubmodule_of_basis hn hs b] at ⊢
  -- Expand only the double dual on the right; the exponential detects integral values.
  change _ ↔ ∀ y ∈ _, B (κ⁻¹ • α) y ∈ (1 : Submodule ℤ ℝ)
  simp only [exp_period_iff, map_smul, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [B.dualSubmodule_dualSubmodule_of_basis hn hs b]

/-- The period lattice inside `P`: after dividing by the nonzero level its
elements pair integrally with every vector of `P`. -/
noncomputable def levelPeriods (B : LinearMap.BilinForm ℝ V) (P : Submodule ℤ V) (κ : ℝ) : Submodule ℤ P :=
  (B.dualSubmodule P).comap
    (((κ⁻¹ • LinearMap.id : V →ₗ[ℝ] V).restrictScalars ℤ) ∘ₗ P.subtype)

/-- Exponentiating pairing with a weight `α` defines a character on weights
modulo the period lattice. -/
noncomputable def levelPairingCharacter (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (P : Submodule ℤ V) (κ : ℝ) (α : P) : AddChar (P ⧸ levelPeriods B P κ) ℂ where
  toFun := Quotient.lift (fun y : P ↦ Complex.exp ((B α y / κ : ℝ) * (2 * (Real.pi : ℂ) * I))) <| by
    intro u v huv
    have hmem := (Submodule.Quotient.eq (levelPeriods B P κ)).mp (Quotient.sound huv)
    have e : B (κ⁻¹ • ((u : V) - v)) α ∈ (1 : Submodule ℤ ℝ) := hmem α α.property
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hs.eq] at e
    rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← Complex.ofReal_sub, ← sub_div,
      ← map_sub]
    exact (exp_period_iff _).mpr (by simpa only [div_eq_inv_mul] using e)
  map_zero_eq_one' := by
    change Complex.exp ((B α (0 : V) / κ : ℝ) * _) = 1
    simp
  map_add_eq_mul' := by
    intro x y
    induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
        change Complex.exp ((B α ((x : V) + y) / κ : ℝ) * _) = _ * _
        rw [map_add, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]
        rfl

/-- The finite sum over `P/κQ∨` is its cardinality for `α ∈ κQ∨` and zero
otherwise. Here `b` spans the coroot lattice and `P` is its dual. -/
theorem levelPairingCharacter_sum {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (B : LinearMap.BilinForm ℝ V) (hn : B.Nondegenerate) (hs : B.IsSymm) (κ : ℝ)
    (α : B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    [Fintype ((B.dualSubmodule (Submodule.span ℤ (Set.range b))) ⧸ levelPeriods B _ κ)]
    [Decidable (κ⁻¹ • (α : V) ∈ Submodule.span ℤ (Set.range b))] :
    ∑ y, levelPairingCharacter B hs _ κ α y =
      if κ⁻¹ • (α : V) ∈ Submodule.span ℤ (Set.range b) then
        (Fintype.card ((B.dualSubmodule (Submodule.span ℤ (Set.range b))) ⧸ levelPeriods B _ κ) : ℂ)
      else 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  congr 1
  apply propext
  rw [← levelPairing_annihilator b B hn hs, AddChar.eq_zero_iff]
  constructor
  · intro h y hy
    exact h (Submodule.Quotient.mk ⟨y, hy⟩)
  · intro h y
    induction y using Submodule.Quotient.induction_on with | _ z => exact h z z.property

end CatLib
