/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:06:46 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticTraceIndex
import Mathlib.Tactic.FinCases

/-! # An order-seven obstruction in characteristic two

The companion matrix of X³+X+1 and its inverse have different traces.
Extending by the identity gives a witness in GL₈(2), so the symplectic
group omits at least one factor of 7 from the order of GL₈(2).
-/

public section
namespace CatLib.SymplecticPrime

open Matrix
open scoped MatrixGroups

variable {ι κ ν F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] [Field F]

theorem trace_extendBlock (e : ι ⊕ κ ≃ ν) (A : Matrix ι ι F) :
    trace (extendBlock e A 1) = trace A + trace (1 : Matrix κ κ F) := by
  rw [extendBlock, trace_reindex, map_one]
  unfold trace
  rw [Fintype.sum_sum_type]
  rfl

theorem pow_extendBlock (e : ι ⊕ κ ≃ ν) (A : Matrix ι ι F) (m : ℕ) :
    extendBlock e A 1 ^ m = extendBlock e (A^m) 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, extendBlock_mul, one_mul, pow_succ]

/-- An order-seven element in characteristic two that cannot preserve
a nondegenerate alternating form. -/
theorem seven_trace (e : Fin 3 ⊕ κ ≃ ν) (char : (1 : F) + 1 = 0) :
    ∃ g : GL ν F, g^7 = 1 ∧ trace g.val ≠ trace (g⁻¹).val := by
  let A : Matrix (Fin 3) (Fin 3) F := !![0,0,1; 1,0,1; 0,1,0]
  let B : Matrix (Fin 3) (Fin 3) F := !![1,1,0; 0,0,1; 1,0,0]
  have ab : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,Matrix.mul_apply, Fin.sum_univ_three,char]
  have ba : B * A = 1 := mul_eq_one_comm.mp ab
  have cube : A^3 = A+1 := by
    rw [pow_succ, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.mul_apply, Fin.sum_univ_three]
  have twice : A+A = 0 := by
    simpa only [add_smul, one_smul, zero_smul] using congrArg (fun t : F => t • A) char
  have pow : A^7 = 1 := by
    have sixth : A^6 = A^2 + 1 := by
      rw [show 6 = 3+3 by decide, pow_add, cube, add_mul, mul_add, one_mul, mul_one, sq,
        add_assoc, ← add_assoc A A, twice, zero_add]
    rw [pow_succ, sixth, add_mul, one_mul, ← pow_succ, cube, add_right_comm, twice, zero_add]
  let g : GL ν F := ⟨extendBlock e A 1, extendBlock e B 1,
    by rw [extendBlock_mul, ab, one_mul, extendBlock_one],
    by rw [extendBlock_mul, ba, one_mul, extendBlock_one]⟩
  refine ⟨g,Units.ext ?_,?_⟩
  · rw [Units.val_pow_eq_pow_val]
    change extendBlock e A 1 ^ 7 = 1
    rw [pow_extendBlock, pow, extendBlock_one]
  · change trace (extendBlock e A 1) ≠ trace (extendBlock e B 1)
    rw [trace_extendBlock, trace_extendBlock, ne_eq, add_left_inj]
    simp [A,B,trace,Fin.sum_univ_three]

variable [Finite F]

/-- The factor 7 occurs only once in the order of Sp₈(2), and at
most once in every quotient. -/
theorem seven_square (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (hn : Nat.card ι = 4) (hq : Nat.card F = 2) :
    ¬ 7^2 ∣ Nat.card (symplecticGroup ι F ⧸ N) := by
  let := Fintype.ofFinite F
  let e : ι ⊕ ι ≃ Fin 8 := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card, hn])
  let f := linearInclusion e F
  have two := FiniteField.cast_card_eq_zero F
  rw [← Nat.card_eq_fintype_card, hq] at two
  obtain ⟨g,pow,ne⟩ := seven_trace (F := F)
    (Fintype.equivOfCardEq (by decide) : Fin 3 ⊕ Fin 5 ≃ Fin 8) (by simpa [one_add_one_eq_two] using two)
  have index := dvd_index_of_trace_ne f.range (fun _ => trace_image_inverse e)
    (by decide : Nat.Prime 7) g pow ne
  intro square
  have size : Nat.card f.range = Nat.card (symplecticGroup ι F) :=
    (Nat.card_congr (MonoidHom.ofInjective (linearInclusion_injective e)).toEquiv).symm
  have bad := Nat.mul_dvd_mul index (square.trans (Subgroup.card_quotient_dvd_card N))
  rw [← size, Subgroup.index_mul_card, card_GL_field, ← Nat.card_eq_fintype_card, hq] at bad
  exact absurd bad (by decide)

end CatLib.SymplecticPrime
