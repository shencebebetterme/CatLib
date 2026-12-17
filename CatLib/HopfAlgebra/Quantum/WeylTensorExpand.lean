/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:00:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylTensorSum
public import CatLib.HopfAlgebra.Quantum.WeightWord

/-! # Expanding a quantum reflection on a tensor product

The offset `u` records the deviation of the two outputs from their
individually reflected weights. At fixed offset, the two toral powers
in the coproduct combine into a scalar times two independent sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable (X : WeightModule D) (i : ι)
local notation "q" => (D.param i)
local notation "c" => (-weight (D.param i) (-1))

/-- A reflection sum in one tensor factor with the offset `u` in its exponent. -/
def leg (d u : ℤ) (x : X.obj.V) : X.obj.V :=
  ∑ t ∈ range (cap X i+1), (-weight q (u-1))^t • block X i .pos d t x

variable [CharZero k] {X} {Y : WeightModule D} {x : X.obj.V} {y : Y.obj.V}
variable {a b : ι → ℤ}
local notation "T" => tensor X Y

omit [CharZero k] in
private theorem weight_pow (z : ℤ) (r : ℕ) : weight q z ^ r = weight q (z*r) := by
  rw [weight_eq, weight_eq, zpow_mul, zpow_natCast]

private theorem tensor_pos (x : X.obj.V) (hy : Y.p.proj b y = y) (t : ℕ) :
    (T).obj.ρ (dp D .pos i t) (x ⊗ₜ[k] y) =
      ∑ p ∈ antidiagonal t, weight q (p.1*(b i+p.2)) •
        (X.obj.ρ (dp D .pos i p.1) x ⊗ₜ[k] Y.obj.ρ (dp D .pos i p.2) y) := by
  change (FiniteModuleRep.tensor X.obj Y.obj).ρ _ _ = _
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D .pos i t)) = _
  rw [coproduct_pos, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply,
    map_mul, Module.End.mul_apply,
    eigen_pow _ (Y.hasWeight_of_proj (Y.proj_dp_of_proj hy .pos i p.2) i), Pi.add_apply,
    displacement, D.diag, tmul_smul, smul_smul, weight_pow, ← weight_add]
  congr 2
  ring

private theorem tensor_neg (hx : X.p.proj a x = x) (y : Y.obj.V) (t : ℕ) :
    (T).obj.ρ (dp D .neg i t) (x ⊗ₜ[k] y) =
      ∑ p ∈ antidiagonal t, weight q (p.2*(p.1-a i)) •
        (X.obj.ρ (dp D .neg i p.1) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i p.2) y) := by
  change (FiniteModuleRep.tensor X.obj Y.obj).ρ _ _ = _
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D .neg i t)) = _
  rw [coproduct_neg, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply,
    map_mul, Module.End.mul_apply,
    eigen_pow _ ((X.hasWeight_of_proj (X.proj_dp_of_proj hx .neg i p.1)).torusInv_apply i),
    Pi.add_apply, displacement, D.diag, ← smul_tmul', smul_smul, weight_pow, ← weight_add]
  congr 2
  ring

private def pair (a b : ι → ℤ) (x : X.obj.V) (y : Y.obj.V) (r s : ℕ) :
    X.obj.V ⊗[k] Y.obj.V :=
  if 0 ≤ a i+b i+((r+s : ℕ) : ℤ) then
    c^(r+s) • weight q (r*(b i+s)) • (T).obj.ρ (dp D .neg i (a i+b i+((r+s : ℕ) : ℤ)).toNat)
      (X.obj.ρ (dp D .pos i r) x ⊗ₜ[k] Y.obj.ρ (dp D .pos i s) y)
  else 0

private theorem pair_sum (hx : X.p.proj a x = x) (hy : Y.p.proj b y = y) :
    operator (T) i (x ⊗ₜ[k] y) =
      ∑ r ∈ range (cap X i+1), ∑ s ∈ range (cap Y i+1), pair i a b x y r s := by
  have hz (r s : ℕ) (h : cap X i < r ∨ cap Y i < s) : pair i a b x y r s = 0 := by
    unfold pair
    split
    · rcases h with h | h
      · rw [(X.p.integrable i).choose_spec r h .pos, LinearMap.zero_apply, zero_tmul,
          map_zero, smul_zero, smul_zero]
      · rw [(Y.p.integrable i).choose_spec s h .pos, LinearMap.zero_apply, tmul_zero,
          map_zero, smul_zero, smul_zero]
    · rfl
  have hb (t : ℕ) (h : cap X i + cap Y i < t) :
      (T).obj.ρ (dp D .pos i t) (x ⊗ₜ[k] y) = 0 :=
    MinusculeOrbit.kills_tensor D .pos i (X := X.obj) (Y := Y.obj)
      (fun r hr => by rw [(X.p.integrable i).choose_spec r hr .pos, LinearMap.zero_apply])
      (fun s hs => by rw [(Y.p.integrable i).choose_spec s hs .pos, LinearMap.zero_apply]) h
  rw [apply_of_proj i (proj_tmul X Y hx hy) hb, partialSum, LinearMap.sum_apply,
    ← sum_split le_rfl _ hz]
  refine sum_congr rfl fun t _ => ?_
  rw [term, Pi.add_apply]
  split
  · rw [LinearMap.smul_apply, Module.End.mul_apply, tensor_pos i x hy, map_sum, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [pair, mem_antidiagonal.mp hp, ite_eq_left ‹_›, map_smul]
  · rw [LinearMap.zero_apply]
    exact (sum_eq_zero fun p hp =>
      by rw [pair, mem_antidiagonal.mp hp, ite_eq_right ‹_›]).symm

omit [CharZero k] in
private theorem split_coeff (m l u : ℤ) (r s : ℕ) :
    c^(r+s) * (weight q (r*(l+s)) * weight q ((l+s-u)*((m+r+u)-(m+r*2)))) =
      weight q (u*(l-u)) * ((-weight q (u-1))^r * (-weight q (u-1))^s) := by
  rw [← pow_add, show -weight q (u-1) = c * weight q u by
    rw [neg_mul, ← weight_add, show (-1 : ℤ)+u = u-1 by ring], mul_pow, mul_left_comm
      (weight q (u*(l-u))), weight_pow, ← weight_add, ← weight_add]
  congr 2
  push_cast
  ring

private theorem pair_offset (hx : X.p.proj a x = x) (y : Y.obj.V) (b : ι → ℤ)
    {M r s : ℕ} (hr : a i+r ≤ M) (hs : b i+s ≤ M) :
    pair i a b x y r s = ∑ u ∈ Icc (-(M : ℤ)) M, weight q (u*(b i-u)) •
      (((-weight q (u-1))^r • block X i .pos (a i+u) r x) ⊗ₜ[k]
       ((-weight q (u-1))^s • block Y i .pos (b i-u) s y)) := by
  let f (v w : ℕ) := c^(r+s) • weight q (r*(b i+s)) •
    weight q (w*(v-(a i + r*2))) •
      (X.obj.ρ (dp D .neg i v) (X.obj.ρ (dp D .pos i r) x) ⊗ₜ[k]
        Y.obj.ρ (dp D .neg i w) (Y.obj.ρ (dp D .pos i s) y))
  refine Eq.trans ?_ (sum_offset hr hs f _ ?_ ?_)
  · rw [pair, show a i+b i+((r+s : ℕ) : ℤ) = a i+r+(b i+s) by omega]
    split
    · rw [tensor_neg i (X.proj_dp_of_proj hx .pos i r), Pi.add_apply, displacement,
        D.diag, smul_sum, smul_sum]
    · rfl
  · intro u v w hv hw
    rw [block.eq_def, block.eq_def, ite_eq_left (by omega), ite_eq_left (by omega),
      show (a i+u+r).toNat = v by omega, show (b i-u+s).toNat = w by omega]
    unfold f
    rw [hv, hw, smul_tmul_smul, smul_smul (weight q (r*(b i+s))), smul_smul,
      smul_smul, split_coeff]
  · intro u hu
    rcases hu with hu | hu
    · rw [block.eq_def, ite_eq_right (by omega), smul_zero, zero_tmul, smul_zero]
    · rw [block.eq_def Y, ite_eq_right (by omega), smul_zero, tmul_zero, smul_zero]

/-- Expansion by the signed deviation from the individually reflected weights. -/
theorem tensor_expand (hx : X.p.proj a x = x) (hy : Y.p.proj b y = y)
    {M : ℕ} (hm : a i+cap X i ≤ M) (hl : b i+cap Y i ≤ M) :
    operator (T) i (x ⊗ₜ[k] y) = ∑ u ∈ Icc (-(M : ℤ)) M, weight q (u*(b i-u)) •
      (leg X i (a i+u) u x ⊗ₜ[k] leg Y i (b i-u) u y) := by
  rw [pair_sum i hx hy]
  simp only [leg, sum_tmul, smul_sum]
  simp only [tmul_sum, smul_sum]
  rw [sum_comm (s := Icc _ _)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm (s := Icc _ _)]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hr hs
  exact pair_offset i hx y b (by omega) (by omega)

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
