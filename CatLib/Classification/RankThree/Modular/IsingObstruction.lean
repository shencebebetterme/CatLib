/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:50:52 +08:00
-/
module

public import CatLib.Classification.RankThree.Modular.IsingRealization
public import CatLib.Modular.DatumReindex
public import CatLib.Models.Ising.Modular

/-! # Ising modular data with a free spin parameter

The modular group relations hold for every nonzero spin parameter.
The underlying S-matrix and integral row ring come from the actual
Ising category. Among these data exactly eight parameters are realizable.
In particular, finite order of T is insufficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The integral row ring on the ordered labels of the standard model. -/
def standardDatum : ModularDatum ℂ Label := by
  let e : Label ≃ SimpleClass Category := GradedVec.simpleClassEquiv ℂ
  let := Fintype.ofEquiv Label e
  exact (modularDatumOfRibbon ℂ ribbon modular).reindex e

theorem standardDatum_vacuum : standardDatum.vacuum = 0 := by
  let e : Label ≃ SimpleClass Category := GradedVec.simpleClassEquiv ℂ
  change e.symm (fusionUnitClass ℂ) = 0
  exact e.symm_apply_eq.mpr rfl

theorem standardDatum_S : standardDatum.S = S := sMatrix_eq

private theorem free_spin_cubic (z : ℂ) :
    (S * diagonal ![(1 : ℂ), -1, z]) ^ 3 = (2 * z) • S ^ 2 := by
  let A := diagonal ![(1 : ℂ), -1, z]
  have hs : dimension 2 ^ 2 = 2 := by
    rw [dimension_spin]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h : A * (S * A * S) * A = (2 * z) • S := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.mul_apply]
    simp only [A, mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_three, Matrix.smul_apply, S] <;>
      ring_nf <;> simp [hs] <;> ring
  change (S * A) ^ 3 = _
  rw [pow_two S, ← mul_smul_comm, ← h]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The ordered Ising datum with actual spin twist `z`. The inverse
appears on the diagonal of T. -/
def spinDatum (z : ℂˣ) : ModularDatum ℂ Label :=
  { standardDatum with
    T := ![1, -1, z⁻¹]
    T_vacuum := by rw [standardDatum_vacuum]; rfl
    cubic := by
      refine ⟨Units.mk0 _ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) (z⁻¹).ne_zero), ?_⟩
      rw [standardDatum_S]
      change (S * diagonal (fun i => (![1, -1, z⁻¹] i : ℂˣ).val)) ^ 3 = _
      have q : (fun i => (![1, -1, z⁻¹] i : ℂˣ).val) = ![(1 : ℂ), -1, (z⁻¹ : ℂˣ).val] := by
        funext i
        fin_cases i <;> rfl
      rw [q]
      exact free_spin_cubic _
    commute_sq := by
      rw [standardDatum_S, pow_two, S_squared, Commute, SemiconjBy,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one] }

variable (z : ℂˣ)

theorem spinDatum_S : (spinDatum z).S = S := standardDatum_S

theorem spinDatum_T : (spinDatum z).T = ![1, -1, z⁻¹] := rfl

theorem spinDatum_vacuum : (spinDatum z).vacuum = 0 := standardDatum_vacuum

theorem spinDatum_row : (spinDatum z).IsingVacuumRow (Equiv.refl _) := by
  refine ⟨(spinDatum_vacuum z).symm, ?_, ?_⟩
  · rw [spinDatum_S, spinDatum_vacuum]; rfl
  · rw [spinDatum_S, spinDatum_vacuum]
    change dimension 2 ^ 2 = 2
    rw [dimension_spin]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The parameter test leaves exactly the eight odd sixteenth roots. -/
theorem spinDatum_realizable_iff :
    (spinDatum z).IsRealizable ↔ (z : ℂ) ^ 8 = -1 := by
  rw [(spinDatum_row z).realizable_iff_spin]
  change (((z⁻¹)⁻¹ : ℂˣ).val ^ 8 = -1) ↔ _
  rw [inv_inv]

/-- A finite-order diagonal, the standard Ising S-matrix and the full
modular-datum axioms, including the integral lattice, can coexist with
failure of categorification. -/
theorem nonrealizable_involutive_diagonal :
    (spinDatum 1).S = S ∧ (∀ i, (spinDatum 1).T i ^ 2 = 1) ∧
      ¬ (spinDatum 1).IsRealizable := by
  refine ⟨spinDatum_S 1, ?_, ?_⟩
  · intro i
    rw [spinDatum_T]
    fin_cases i <;> simp
  · rw [spinDatum_realizable_iff]
    norm_num

end CatLib.Ising
