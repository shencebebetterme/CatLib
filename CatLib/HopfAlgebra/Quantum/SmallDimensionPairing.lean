/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:15:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimensionTorus
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningTorus

/-! # Coordinate functionals for ordered simple-root strings

At the weight with every coordinate equal to `a`, the vacuum pairing of a
raising string of length `a` with a lowering string is zero in all other
lengths and one at the matching divided power. This holds in the full
reduced algebra, prior to any finite dimensionality argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι) (n : ℕ)
local notation "S" => Specialized D
local notation "H" => Reduced D n
local notation "π" => reduce D n

/-- Reduced powers in the two halves. -/
def reducedPower (s : Half) (j : ι) (a : ℕ) := π (dp D s j a)

def reducedTorus (j : ι) := π (specialize D (torus D j))

def reducedInv (j : ι) := π (specialize D (torusInv D j))

@[simp] theorem reducedPower_zero (s : Half) (j : ι) : reducedPower D n s j 0 = 1 := by
  rw [reducedPower, dp_zero, map_one]

theorem reducedPower_one_pow (s : Half) (j : ι) (a : ℕ) :
    reducedPower D n s j 1 ^ a =
      quantumFactorial (D.param j) a • reducedPower D n s j a := by
  rw [reducedPower, ← map_pow, ordinary_pow, map_smul, reducedPower]

structure Vacuum (a : ℕ) where
  form : H →ₗ[k] k
  right : ∀ u j, form (u * reducedTorus D n j) = weight (D.param j) a * form u
  left : ∀ u j, form (reducedTorus D n j * u) = weight (D.param j) a * form u
  raise : ∀ u i b, form (u * reducedPower D n .pos i (b+1)) = 0
  lower : ∀ u i b, form (reducedPower D n .neg i (b+1) * u) = 0
  diagonal : ∀ i, form (π (toralBinomial D i 0 a)) = 1

variable {D n}

theorem exists_vacuum (hp : ∀ i, IsPrimitiveRoot (D.param i) n) (a : ℕ) :
    Nonempty (Vacuum D n a) := by
  obtain ⟨f,_,ht,ht',he,hf,hb⟩ := exists_vermaCoefficient_full D (fun _ => a)
  obtain ⟨g,hg⟩ := vermaCoefficient_descends D hp (fun _ => a) f ht
  refine ⟨⟨g,?_,?_,?_,?_,fun i => (hg _).trans (hb i a rfl)⟩⟩
  · intro u j
    obtain ⟨u,rfl⟩ := reduce_surjective D n u
    rw [reducedTorus, ← map_mul, hg, ht, hg]
  · intro u j
    obtain ⟨u,rfl⟩ := reduce_surjective D n u
    rw [reducedTorus, ← map_mul, hg, ht', hg]
  · intro u j b
    obtain ⟨u,rfl⟩ := reduce_surjective D n u
    rw [reducedPower, ← map_mul, hg, he]
  · intro u j b
    obtain ⟨u,rfl⟩ := reduce_surjective D n u
    rw [reducedPower, ← map_mul, hg, hf]

namespace Vacuum
variable {a : ℕ} (v : Vacuum D n a)

theorem inv_left (u : H) (j : ι) :
    v.form (reducedInv D n j * u) = weight (D.param j) (-a) * v.form u := by
  have e : reducedTorus D n j * reducedInv D n j = 1 := by
    have h : specialize D (torus D j) * specialize D (torusInv D j) = 1 :=
      (generator_relations D).inv_right j
    rw [reducedTorus, reducedInv, ← map_mul, h, map_one]
  have h := v.left (reducedInv D n j * u) j
  rw [← mul_assoc, e, one_mul] at h
  rw [h, ← mul_assoc, ← weight_add, neg_add_cancel, weight_zero, one_mul]

theorem torus_pow (u : H) (j : ι) (r : ℕ) :
    v.form (reducedTorus D n j ^ r * u) = weight (D.param j) (r*a : ℤ) * v.form u := by
  induction r with
  | zero => simp
  | succ r h =>
    rw [pow_succ', mul_assoc, v.left, h, ← mul_assoc, ← weight_add,
      Nat.cast_succ, add_mul, one_mul, add_comm (a : ℤ)]

theorem inv_pow (u : H) (j : ι) (r : ℕ) :
    v.form (reducedInv D n j ^ r * u) = weight (D.param j) (r*(-a) : ℤ) * v.form u := by
  induction r with
  | zero => simp
  | succ r h =>
    rw [pow_succ', mul_assoc, v.inv_left, h, ← mul_assoc, ← weight_add,
      Nat.cast_succ, add_mul, one_mul, add_comm (-(a : ℤ))]

theorem pair (i : ι) (b c : ℕ) (h : b = a ∨ c = a) :
    v.form (reducedPower D n .pos i b * reducedPower D n .neg i c) =
      if b = c then 1 else 0 := by
  rw [reducedPower, reducedPower, ← map_mul, dp_straightening, map_sum, map_sum]
  have none (j : ℕ) (hj : j ≠ b ∨ j ≠ c) (le : j < min b c + 1) :
      v.form (π (dp D .neg i (c-j) * toralBinomial D i (2*j-b-c) j *
        dp D .pos i (b-j))) = 0 := by
    rw [map_mul π, map_mul π]
    rcases hj with e | e
    · rw [show b-j = (b-j-1)+1 by omega]
      exact v.raise _ _ _
    · rw [show c-j = (c-j-1)+1 by omega, mul_assoc]
      exact v.lower _ _ _
  by_cases e : b = c
  · subst c
    have e : b = a := by tauto
    subst b
    rw [min_self, Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self _)),
      Nat.sub_self, dp_zero, dp_zero, one_mul, mul_one, show 2*(a:ℤ)-a-a = 0 by omega,
      v.diagonal, ite_eq_left rfl]
    exact fun j hj e => none j (.inl e) (by simpa using hj)
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero fun j hj => none j (by omega) (Finset.mem_range.mp hj)

def rightAux (i : ι) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
    (v.form ∘ₗ LinearMap.mulRight k (reducedPower D n .neg i a))

def leftAux (i : ι) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map
    (v.form ∘ₗ LinearMap.mulLeft k (reducedPower D n .pos i a)) LinearMap.id

private theorem rightAux_apply (i : ι) (x y : H) : v.rightAux i (x ⊗ₜ[k] y) =
    v.form (y * reducedPower D n .neg i a) • x := by simp [rightAux]

private theorem leftAux_apply (i : ι) (x y : H) : v.leftAux i (x ⊗ₜ[k] y) =
    v.form (reducedPower D n .pos i a * x) • y := by simp [leftAux]

/-- Contraction removing a raising string on the right. -/
def removePos (i : ι) : H →ₗ[k] H := v.rightAux i ∘ₗ comul

/-- Contraction removing a lowering string on the left. -/
def removeNeg (i : ι) : H →ₗ[k] H := v.leftAux i ∘ₗ comul

private theorem comul_pos (i : ι) (b : ℕ) :
    comul (R := k) (reducedPower D n .pos i b) =
      ∑ p ∈ Finset.antidiagonal b, weight (D.param i) (-(p.1 : ℤ)*p.2) •
        (reducedPower D n .pos i p.1 ⊗ₜ[k]
          (reducedTorus D n i ^ p.1 * reducedPower D n .pos i p.2)) := by
  rw [reducedPower, ← CoalgHomClass.map_comp_comul_apply]
  change Algebra.TensorProduct.map (π).toAlgHom (π).toAlgHom (specializedCoproduct D (dp D .pos i b)) = _
  rw [coproduct_pos, map_sum]
  have ev (x : Specialized D) : (π).toAlgHom x = π x := rfl
  simp only [map_smul, Algebra.TensorProduct.map_tmul, reducedPower, reducedTorus,
    ev, map_mul, map_pow]

private theorem comul_neg (i : ι) (b : ℕ) :
    comul (R := k) (reducedPower D n .neg i b) =
      ∑ p ∈ Finset.antidiagonal b, weight (D.param i) (-(p.1 : ℤ)*p.2) •
        ((reducedInv D n i ^ p.2 * reducedPower D n .neg i p.1) ⊗ₜ[k]
          reducedPower D n .neg i p.2) := by
  rw [reducedPower, ← CoalgHomClass.map_comp_comul_apply]
  change Algebra.TensorProduct.map (π).toAlgHom (π).toAlgHom (specializedCoproduct D (dp D .neg i b)) = _
  rw [coproduct_neg, map_sum]
  have ev (x : Specialized D) : (π).toAlgHom x = π x := rfl
  simp only [map_smul, Algebra.TensorProduct.map_tmul, reducedPower, reducedInv,
    ev, map_mul, map_pow]

theorem slide_pos (i j : ι) (r : ℕ) :
    reducedPower D n .pos i a * reducedInv D n j ^ r =
      weight (D.param j) (r * displacement D .pos i a j) •
        (reducedInv D n j ^ r * reducedPower D n .pos i a) := by
  induction r with
  | zero => simp
  | succ r h =>
    have e := congrArg (reduce D n) (dp_torusInv D .pos i a j)
    rw [map_mul, map_smul, map_mul] at e
    change reducedPower D n .pos i a * reducedInv D n j =
      weight (D.param j) _ • (reducedInv D n j * reducedPower D n .pos i a) at e
    rw [pow_succ, ← mul_assoc, h, smul_mul_assoc, mul_assoc, e, mul_smul_comm,
      smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul, mul_assoc]

theorem removePos_power (i : ι) (b : ℕ) (hb : b ≤ a) :
    v.removePos i (reducedPower D n .pos i b) = if b = a then 1 else 0 := by
  rw [removePos, LinearMap.comp_apply, comul_pos, map_sum,
    Finset.sum_eq_single_of_mem (0,b) (Finset.mem_antidiagonal.mpr (zero_add b))]
  · simp only [rightAux_apply, Nat.cast_zero, neg_zero, zero_mul, weight_zero,
      one_smul, pow_zero, one_mul, reducedPower_zero, v.pair i b a (.inr rfl)]
    split <;> simp
  rintro ⟨p,q⟩ hp hne
  have e : p+q = b := Finset.mem_antidiagonal.mp hp
  have ne : q ≠ a := by rintro rfl; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [map_smul, rightAux_apply, mul_assoc, v.torus_pow, v.pair i q a (.inr rfl),
    ite_eq_right ne, mul_zero, zero_smul, smul_zero]

theorem removeNeg_power (i : ι) (b : ℕ) (hb : b ≤ a) :
    v.removeNeg i (reducedPower D n .neg i b) = if b = a then 1 else 0 := by
  rw [removeNeg, LinearMap.comp_apply, comul_neg, map_sum,
    Finset.sum_eq_single_of_mem (b,0) (Finset.mem_antidiagonal.mpr (add_zero b))]
  · simp only [leftAux_apply, Nat.cast_zero, mul_zero, weight_zero,
      one_smul, pow_zero, one_mul, reducedPower_zero, v.pair i a b (.inl rfl), eq_comm (a := a)]
    split <;> simp
  rintro ⟨p,q⟩ hp hne
  have e : p+q = b := Finset.mem_antidiagonal.mp hp
  have ne : a ≠ p := by rintro rfl; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [map_smul, leftAux_apply, ← mul_assoc, slide_pos i i, smul_mul_assoc, map_smul,
    mul_assoc, v.inv_pow, v.pair i a p (.inl rfl), ite_eq_right ne, mul_zero,
    smul_zero, zero_smul, smul_zero]

end Vacuum
end CatLib.QuantumGroup.Lusztig
