/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:53:28 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Dimension
public import CatLib.Modular.WZW.TypeAProbe

/-! # The type A vector character and its dimension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "V" => exterior hn hk 1

theorem vector_character (b : Weight (T) k) :
    (T).character k (V).val b = ∑ j : J, letter hn k b.val j := by
  rw [← Weight.actualCharacter_eq _ _ ((T).characters _), ← probeValue_integrable,
    exterior_probe hn hk (by omega : 1 ≤ n+1)]
  let e : J ≃ {s : Finset J // s.card = 1} := Equiv.ofBijective
    (fun j => ⟨{j},card_singleton j⟩) (by
      constructor
      · intro i j h
        simpa using congrArg Subtype.val h
      · rintro ⟨s,h⟩
        obtain ⟨i,rfl⟩ := card_eq_one.mp h
        exact ⟨i,rfl⟩)
  exact (Fintype.sum_equiv e _ _ fun j => (prod_singleton _ _).symm).symm

theorem vacuum_prefix (j : J) : prefixSum 0 j = j.val := by
  induction j using Fin.induction with
  | zero => simp [prefixSum]
  | succ i ih => rw [prefix_succ,ih]; simp

theorem vacuum_letter (j : J) :
    letter hn k 0 j = v hn k ^ (n - j.val) * letter hn k 0 (Fin.last n) := by
  have nz : v hn k ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero j.val nz)
  have e := letter_prefix hn k 0 j
  have d := letter_prefix hn k 0 (Fin.last n)
  rw [vacuum_prefix] at e d
  rw [e,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j.val ≤ n)]
  exact d.symm

theorem norm_v_pow {r : ℕ} (lo : 0 < r) (hi : r < κ) :
    ‖v hn k ^ r - 1‖ = 2 * sin (r*π/κ) := by
  have p : 0 < ((κ) : ℝ) := by exact_mod_cast (T).shiftedLevel_pos k
  rw [v,← Complex.exp_nat_mul,show (r : ℂ)*(2*π*Complex.I/κ) =
      Complex.I * ((2*(r*π/κ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_of_nonneg]
  have h : 0 < (r : ℝ) := by exact_mod_cast lo
  apply le_of_lt
  apply mul_pos (by norm_num)
  apply sin_pos_of_pos_of_lt_pi (div_pos (mul_pos h pi_pos) p)
  rw [div_lt_iff₀ p,mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) pi_pos

theorem vector_qdim :
    (V).qdim = sin ((n+1 : ℕ)*π/κ) / sin (π/κ) := by
  have e : ((V).qdim : ℂ) = ∑ j : J, letter hn k 0 j :=
    ((T).character_qdim k (V)).symm.trans (vector_character hn hk _)
  let z := letter hn k 0 (Fin.last n)
  have nz : ‖z‖ = 1 := by
    change ‖Complex.exp ((_ : ℝ) * (2 * (π : ℂ) * Complex.I))‖ = 1
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,zero_sub]
    norm_num
  have sum : ((V).qdim : ℂ) = (v hn k ^ (n+1) - 1) / (v hn k - 1) * z := by
    rw [e,← geom_sum_eq (v_ne_one hn k),← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by
      simpa only [Fin.revPerm_apply,Fin.val_rev,Nat.succ_sub_succ_eq_sub] using vacuum_letter hn (k := k) j
  have r := congrArg norm sum
  have lt : n+1 < κ := by rw [shiftedLevel,dualCoxeter_A]; omega
  have g := norm_v_pow hn (k := k) (by decide : 0 < 1) (by omega)
  simp only [pow_one,Nat.cast_one,one_mul] at g
  rw [Complex.norm_real,Real.norm_of_nonneg (V).qdim_pos.le,norm_mul,nz,mul_one,norm_div,
    norm_v_pow hn (by omega) lt,g,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at r
  exact r

end CatLib.WZW.TypeA
