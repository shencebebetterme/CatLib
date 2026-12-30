/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:46:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdditiveReduction
public import CatLib.FusionCategory.Frobenius.AdicPowers
public import CatLib.FusionCategory.Frobenius.VectorPlace
public import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Integral vectors for a small adic representation

Use the sup norm in the basis used for matrix specialization. A
matrix reducing to the identity acts trivially on the reduction of
the unit ball. We only use closed balls and their open subgroups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open IsUltrametricDist Matrix

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "bV" => Module.finBasis ℂ V
local notation "vκ" => vectorPlace V κ

theorem strict_sum {ι : Type} {f : ι → PadicAlgCl ℓ} (s : Finset ι)
    (h : ∀ i, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h _) ih)

theorem nearOne.move {T : End ℂ V} (h : nearOne (matrixPlace V κ T))
    {v : V} (hv : ‖vκ v‖ ≤ 1) : ‖vκ (T v - v)‖ < 1 := by
  rw [map_sub,vectorPlace_apply]
  have e := Matrix.sub_mulVec (matrixPlace V κ T) 1 (vκ v)
  rw [Matrix.one_mulVec] at e
  rw [← e,pi_norm_lt_iff zero_lt_one]
  intro i
  rw [mulVec,dotProduct]
  apply strict_sum
  intro j
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp hv j)).trans_lt (h i j)

theorem basis_bound (κ : ℂ ≃+* PadicAlgCl ℓ) (i : Fin (finrank ℂ V)) :
    ‖vectorPlace V κ (bV i)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  change ‖κ ((bV).repr (bV i) j)‖ ≤ 1
  simp only [Basis.repr_self,Finsupp.single_apply]
  split <;> simp

theorem nsmul_bound {v : V} (h : ‖vκ v‖ ≤ 1) (n : ℕ) : ‖vκ (n • v)‖ ≤ 1 := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ),norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)).trans h

theorem ell_small {v : V} (h : ‖vκ v‖ ≤ 1) : ‖vκ (ℓ • v)‖ < 1 := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ),norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans_lt (ell_norm _)

theorem val_add_small {v : V} (h : ‖vκ v‖ ≤ 1) (a b : ZMod ℓ) :
    ‖vκ (a.val • v + b.val • v - (a+b).val • v)‖ < 1 := by
  rw [← add_nsmul,ZMod.val_add]
  generalize a.val + b.val = n
  have e : n • v - (n % ℓ) • v = ℓ • ((n / ℓ) • v) := by
    rw [← mul_nsmul,sub_eq_iff_eq_add,← add_nsmul,add_comm,Nat.mod_add_div']
  rw [e]
  exact ell_small (nsmul_bound h _)

theorem dual_bound {d : Dual ℂ V} (a : ∀ i, ‖κ (d (bV i))‖ ≤ 1)
    {v : V} (h : ‖vκ v‖ ≤ 1) : ‖κ (d v)‖ ≤ 1 := by
  have e := (bV).sum_repr v
  conv_lhs => rw [← e]
  rw [map_sum,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [map_smul,smul_eq_mul,map_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (a i)).trans
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp h i)

theorem dual_small {d : Dual ℂ V} (a : ∀ i, ‖κ (d (bV i))‖ ≤ 1)
    {v : V} (h : ‖vκ v‖ < 1) : ‖κ (d v)‖ < 1 := by
  have e := (bV).sum_repr v
  conv_lhs => rw [← e]
  rw [map_sum,map_sum]
  apply strict_sum
  intro i
  rw [map_smul,smul_eq_mul,map_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (a i)).trans_lt
    ((pi_norm_lt_iff zero_lt_one).mp h i)

end CatLib.Frobenius.External.Companion
