/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Pointed.Rank
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Matrix.Basis

/-! # Detecting the dual ranks and noncommutative rings

The input in §2 is the decomposition of the complexified Grothendieck
ring into the matrix blocks indexed by the induced-unit multiplicities.
This determines both the rank and commutativity of the integral ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory
open scoped TensorProduct goldenRatio

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : Type*} [Category* D] [FusionCategory ℂ D] {v : Fin 29 → ℕ}

abbrev Blocks (v : Fin 29 → ℕ) := ∀ i, Matrix (Fin (v i)) (Fin (v i)) ℂ

variable (E : ℂ ⊗[ℤ] GrothendieckRing D ≃ₐ[ℂ] Blocks v)

include E in
theorem dualRank_of_blocks : Nat.card (SimpleClass D) = dualRank v := by
  let := SimpleClass.fintype ℂ D
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis ((simpleBasis (C := D) ℂ).baseChange ℂ),
    E.toLinearEquiv.finrank_eq]
  simp [Blocks, Module.finrank_pi_fintype, Module.finrank_matrix, dualRank, overlap]

private theorem blocks_commute_iff :
    (∀ a b : Blocks v, a * b = b * a) ↔ ∀ i, v i ≤ 1 := by
  constructor
  · intro comm i
    by_contra! hi
    let x : Fin (v i) := ⟨0, by omega⟩
    let y : Fin (v i) := ⟨1, hi⟩
    have ne : y ≠ x := by simp [x,y]
    have h := congrFun (comm (Pi.single i (Matrix.single x x 1))
      (Pi.single i (Matrix.single x y 1))) i
    simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ ne] at h
    simpa using congrArg (fun M => M x y) h
  · intro small a b
    funext i
    ext j k
    have eq (x y : Fin (v i)) : x = y := by have := small i; omega
    simp only [Pi.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [eq s j, eq k j, mul_comm]

include E in
/-- Commutativity can be tested after extending scalars because the simple
classes form an integral basis. -/
theorem grothendieck_commutes_iff :
    (∀ a b : GrothendieckRing D, a * b = b * a) ↔ ∀ i, v i ≤ 1 := by
  rw [← blocks_commute_iff]
  constructor
  · intro h a b
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, rfl⟩ := E.surjective b
    rw [← map_mul, ← map_mul]
    apply congrArg E
    induction a using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | tmul r x =>
      induction b using TensorProduct.inductionOn with
      | add u w hu hw => rw [mul_add, add_mul, hu, hw]
      | tmul s y => rw [Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm r s, h x y]
  · intro h a b
    let := SimpleClass.fintype ℂ D
    let : Module.Free ℤ (GrothendieckRing D) := Module.Free.of_basis (simpleBasis ℂ)
    apply Algebra.TensorProduct.includeRight_injective (R := ℤ) (A := ℂ)
      (by exact Int.cast_injective)
    apply E.injective
    rw [map_mul, map_mul, map_mul, map_mul, h]

include E in
/-- Proposition 2.1, the noncommutative rank-seven characterization. -/
theorem IsFixed.rank_two_iff_noncommutative_seven (h : IsFixed v) :
    heckeRank v = 2 ↔ Nat.card (SimpleClass D) = 7 ∧
      ∃ a b : GrothendieckRing D, a * b ≠ b * a := by
  have eq := not_congr (grothendieck_commutes_iff E)
  push Not at eq
  rw [dualRank_of_blocks E, h.heckeRank_two_iff_nonlinear, eq]

include E in
/-- Theorem 9.1, the rank and commutativity of the dual ring from its blocks. -/
theorem IsFixed.commutative_seven_of_ten (h : IsFixed v) (ten : heckeRank v = 10) :
    Nat.card (SimpleClass D) = 7 ∧ ∀ a b : GrothendieckRing D, a * b = b * a := by
  rw [dualRank_of_blocks E, grothendieck_commutes_iff E]
  have hv : v = fixedList 4 := heckeRank_injective h (isFixed_iff.mpr ⟨4, rfl⟩)
    (ten.trans (rank_table 4).1.symm)
  rw [hv]
  exact ⟨(rank_table 4).2.1, by decide +kernel⟩

/-- Number of invertible simple classes in Table 1. -/
def Row.invertibles : Row → ℕ
  | .r4 | .r16 => 2
  | _ => 1

theorem Row.card_invertibles {r : Row} {e : Fin r.rank ≃ SimpleClass D} (h : r.Realizes e) :
    Nat.card {j : SimpleClass D // IsTensorInvertible j.rep} = r.invertibles := by
  have iff (i : Fin r.rank) : r.a i = 1 ∧ r.b i = 0 ↔ IsTensorInvertible (e i).rep := by
    constructor
    · rintro ⟨ha,hb⟩
      apply tensorInvertible_of_fusionFPDim_sq ℂ
      rw [h, Row.dim, ha, hb]
      norm_num
    · intro inv
      apply GoldenRatio.coeff_nat
      change r.dim i = _
      rw [← h, fusionFPDim_rep_of_invertible ℂ _ inv]
      norm_num
  rw [← Nat.card_congr (e.subtypeEquiv iff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases r <;> decide +kernel

end CatLib.MoritaClassification
