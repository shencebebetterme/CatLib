/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:22:41 +08:00
-/
module

public import CatLib.Modular.WZW.WeightCharacter
public import Mathlib.LinearAlgebra.Basis.SMul

/-! # The Cartan factor on homogeneous tensor products

The scalar on weights `a, b` is `exp(πi (a,b) / κ)`. It is a bicharacter
on the full integral weight lattice. Translation by a simple root gives
the toral eigenvalue. This supplies the diagonal part of a quantum
braiding. The additional root-vector operators are a separate step.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
variable (t : DynkinType) (k : ℕ)

local notation "L" => Fin t.rank → ℤ

theorem lattice_add (a b : L) :
    t.dynkinCoordinates.symm (a+b) = t.dynkinCoordinates.symm a + t.dynkinCoordinates.symm b := by
  apply t.dynkinCoordinates.injective
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [Equiv.apply_symm_apply, dynkinCoordinates_apply, Submodule.coe_add, LinearMap.map_add₂,
    ← dynkinCoordinates_apply, ← dynkinCoordinates_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp

/-- The positive Cartan scalar with the same phase as the conformal twist. -/
def cartanPhase (a b : L) : ℂ := Complex.exp
  ((t.levelForm.form (t.dynkinCoordinates.symm a) (t.dynkinCoordinates.symm b) /
    t.shiftedLevel k : ℝ) * ((Real.pi : ℂ) * Complex.I))

theorem cartanPhase_ne_zero (a b : L) : t.cartanPhase k a b ≠ 0 := Complex.exp_ne_zero _

theorem cartanPhase_symm (a b : L) : t.cartanPhase k a b = t.cartanPhase k b a := by
  unfold cartanPhase
  rw [t.levelForm.symmetric.eq]

theorem cartanPhase_add_left (a b c : L) :
    t.cartanPhase k (a+b) c = t.cartanPhase k a c * t.cartanPhase k b c := by
  unfold cartanPhase
  rw [lattice_add, Submodule.coe_add, LinearMap.map_add₂, add_div, Complex.ofReal_add, add_mul,
    Complex.exp_add]

theorem cartanPhase_add_right (a b c : L) :
    t.cartanPhase k a (b+c) = t.cartanPhase k a b * t.cartanPhase k a c := by
  rw [cartanPhase_symm, cartanPhase_add_left, cartanPhase_symm t k b, cartanPhase_symm t k c]

/-- Two Cartan crossings give the bicharacter of the level quotient. -/
theorem cartanPhase_square (a b : L) :
    t.cartanPhase k a b ^ 2 =
      AlternatingFourier.levelBicharacter t.levelForm.form t.levelForm.symmetric
        t.levelForm.lattice (t.shiftedLevel k)
        (Submodule.Quotient.mk (t.dynkinCoordinates.symm a))
        (Submodule.Quotient.mk (t.dynkinCoordinates.symm b)) := by
  rw [cartanPhase, sq, ← Complex.exp_add]
  change _ = Complex.exp ((t.levelForm.form (t.dynkinCoordinates.symm a)
    (t.dynkinCoordinates.symm b) / t.shiftedLevel k : ℝ) *
      (2 * (Real.pi : ℂ) * Complex.I))
  congr 1
  ring

/-- A simple root has Dynkin coordinates given by its Cartan row.
In the coweight realization it is the rescaled simple coroot. -/
theorem lattice_simple (i : Fin t.rank) :
    (t.dynkinCoordinates.symm (t.cartan i) : Fin t.rank → ℝ) =
      (t.corootScale i : ℝ)⁻¹ • (Pi.single i 1 : Fin t.rank → ℝ) := by
  apply sub_eq_zero.mp
  apply t.levelForm.nondegenerate.1
  intro x
  rw [LinearMap.map_sub₂, sub_eq_zero]
  rw [pi_eq_sum_univ' x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply,
    LinearMap.map_smul₂, levelForm_entry]
  simp only [smul_eq_mul,
    inv_mul_cancel_left₀ (show (t.corootScale i : ℝ) ≠ 0 by
      exact_mod_cast (t.corootScale_pos i).ne')]

/-- The simple-root character is exactly the specialized `Kᵢ` eigenvalue. -/
theorem cartanPhase_simple (i : Fin t.rank) (a : L) :
    t.cartanPhase k (t.cartan i) a = weight ((t.quantumDatum k).param i) (a i) := by
  rw [cartanPhase, lattice_simple, LinearMap.map_smul₂, smul_eq_mul,
    t.levelForm.symmetric.eq, ← t.dynkinCoordinates_apply, Equiv.apply_symm_apply]
  have h : (t.lacing : ℂ) = t.corootScale i * (t.d i : ℂ) := by
    exact_mod_cast (t.corootScale_mul i).symm
  have hd : (t.d i : ℂ) ≠ 0 := by exact_mod_cast (t.d_pos i).ne'
  have hm : (t.corootScale i : ℂ) ≠ 0 := by exact_mod_cast (t.corootScale_pos i).ne'
  rw [weight_eq, Datum.param, Units.val_pow_eq_pow_val]
  change _ = ((t.q k : ℂ) ^ t.d i) ^ (a i)
  change _ = (Complex.exp (Real.pi * Complex.I / ↑(t.lacing * (t.shiftedLevel k))) ^
    t.d i) ^ (a i)
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  rw [h]
  field_simp

/-- Adding a simple root to the first weight multiplies the Cartan
factor by the eigenvalue of the corresponding torus generator. -/
theorem cartanPhase_shift (i : Fin t.rank) (a b : L) :
    t.cartanPhase k (a + t.cartan i) b =
      t.cartanPhase k a b * weight ((t.quantumDatum k).param i) (b i) := by
  rw [cartanPhase_add_left, cartanPhase_simple]

variable {X Y : t.Representations k} {I J : Type*} (p : WeightBasis (t.quantumDatum k) X I)
  (q : WeightBasis (t.quantumDatum k) Y J)

/-- Diagonal Cartan operator on the underlying tensor space in two
homogeneous bases. -/
def cartanFactor : X.V ⊗[ℂ] Y.V ≃ₗ[ℂ] X.V ⊗[ℂ] Y.V :=
  let B := p.basis.tensorProduct q.basis
  B.equiv (B.unitsSMul fun ij => Units.mk0 (t.cartanPhase k (p.degree ij.1) (q.degree ij.2))
    (t.cartanPhase_ne_zero k _ _)) (Equiv.refl _)

theorem cartanFactor_apply (i : I) (j : J) :
    t.cartanFactor k p q (p.basis i ⊗ₜ[ℂ] q.basis j) =
      t.cartanPhase k (p.degree i) (q.degree j) • (p.basis i ⊗ₜ[ℂ] q.basis j) := by
  rw [← Basis.tensorProduct_apply, cartanFactor, Basis.equiv_apply, Equiv.refl_apply,
    Basis.unitsSMul_apply]
  rfl

end CatLib.WZW.DynkinType
