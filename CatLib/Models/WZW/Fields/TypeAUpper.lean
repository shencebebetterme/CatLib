/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:00:00 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeAPair
public import CatLib.Models.WZW.Fields.TypeADimension
public import CatLib.Models.WZW.Fields.Cyclotomic

/-! # The cyclotomic cosets of type A characters -/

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

local notation "N" => (n+1)*κ

theorem zeta_pow : zeta (N) ^ (n+1) = v hn k := by
  rw [zeta,← Complex.exp_nat_mul,v]
  congr 1
  push_cast
  have h : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp

theorem u_eq : u hn k = (zeta (N))⁻¹ := by
  rw [u,zeta,← Complex.exp_neg,neg_div]
  push_cast
  rfl

/-- Equation (43), with the positive exponential of CatLib's Kac–Peterson matrix. -/
theorem character_coset (a b : Weight (T) k) :
    ∃ y ∈ cyclotomic κ, (T).character k a.val b =
      (zeta (N)) ^ (-(boxes a.degree * boxes (fun j => (b.val j : ℤ)+1))) * y := by
  let x : Fin n → ℤ := fun j => (b.val j : ℤ)+1
  let r := -(boxes a.degree * boxes x)
  let : Fintype a.alcoveModule.Index := a.alcoveFintype
  have term (i : a.alcoveModule.Index) : ∃ z : ℤ,
      (T).phase k b ((T).dynkinCoordinates.symm (a.alcoveModule.p.degree i)) =
        zeta (N) ^ r * v hn k ^ z := by
    obtain ⟨z,hz⟩ := pair_degree hn x a i
    rw [pair_formula hn x a.degree] at hz
    refine ⟨(∑ j : J, rows x j * rows a.degree j)+z,?_⟩
    change Complex.exp ((pair hn x (a.alcoveModule.p.degree i) / κ : ℝ) *
      (2 * (π : ℂ) * Complex.I)) = _
    rw [hz,zeta,v,← Complex.exp_int_mul,← Complex.exp_int_mul,← Complex.exp_add]
    congr 1
    unfold r
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  choose z hz using term
  refine ⟨∑ i, v hn k ^ z i, IntermediateField.sum_mem _ (fun i _ =>
    IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ (zeta κ)) _),?_⟩
  rw [← a.actualCharacter_eq b ((T).characters a),Weight.actualCharacter, mul_sum]
  exact sum_congr rfl fun i _ => hz i

theorem eigenvalueField_le : eigenvalueField (T) k ≤ cyclotomic (N) := by
  have h : zeta (N) ∈ cyclotomic (N) := mem_adjoin_simple_self ℚ _
  have le : cyclotomic κ ≤ cyclotomic (N) :=
    adjoin_simple_le_iff.mpr (show v hn k ∈ cyclotomic (N) by
      rw [← zeta_pow hn]; exact (cyclotomic (N)).toSubfield.pow_mem h _)
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  obtain ⟨y,hy,e⟩ := character_coset hn a b
  rw [e]
  exact IntermediateField.mul_mem _ (IntermediateField.pow_mem _ h _) (le hy)

end CatLib.WZW.TypeA
