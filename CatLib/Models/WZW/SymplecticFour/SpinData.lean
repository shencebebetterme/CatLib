/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:35:30 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Spin
public import CatLib.Models.WZW.SymplecticFour.Dimensions

/-! # Scalar and fusion identities for the spin matrices
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin


def rho : Label := ⟨![1,1,1], by decide⟩
def wedge : Label := ⟨![0,1,0], by decide⟩
def sym : Label := ⟨![2,0,0], by decide⟩

def nb : I → Label :=
  ![⟨![0,1,1], by decide⟩, ⟨![0,2,1], by decide⟩, ⟨![1,0,2], by decide⟩,
    ⟨![1,2,0], by decide⟩, ⟨![2,0,1], by decide⟩, ⟨![2,1,1], by decide⟩]

theorem nb_inj : Function.Injective nb :=
  fun i j ↦ (show ∀ i j, nb i = nb j → i = j by decide +kernel) i j

theorem adj_rho : ∀ a, Adj rho a ↔ ∃ i, nb i = a := by decide +kernel

theorem adj_vector : ∀ a, Adj vector a ↔ a = empty ∨ a = wedge ∨ a = sym := by
  decide +kernel

def H (i : I) := ζ ^ h i
def b (i : I) := q * H i ^ 2
def δ := q - q⁻¹
def u (a : Label) := a.twist / rho.twist

theorem q_ne : q ≠ 0 := Complex.exp_ne_zero _
theorem H_ne (i : I) : H i ≠ 0 := pow_ne_zero _ (ζ_primitive.ne_zero (by decide))
theorem b_ne (i : I) : b i ≠ 0 := mul_ne_zero q_ne (pow_ne_zero _ (H_ne i))

theorem q_prim : IsPrimitiveRoot q 32 := by
  unfold q
  convert Complex.isPrimitiveRoot_exp 32 (by decide) using 2
  push_cast
  ring

theorem qmod (n : ℕ) : q ^ n = q ^ (n % 32) := by
  conv => lhs; rw [← Nat.mod_add_div n 32, pow_add, pow_mul, q_prim.pow_eq_one, one_pow, mul_one]

theorem b_pow (i : I) : b i = q ^ (1 + 4 * h i) := by
  rw [b, H, ← q_sq, ← pow_mul, ← pow_mul, pow_add, pow_one,
    show 2 * (h i * 2) = 4 * h i by omega]

theorem nb_twist (i : I) : (nb i).twist = rho.twist * b i := by
  rw [twist_pow, twist_pow, b_pow, ← pow_add, qmod, qmod (exponent rho + _)]
  exact congrArg (q ^ ·) ((show ∀ j, exponent (nb j) % 32 =
    (exponent rho + (1 + 4 * h j)) % 32 by decide +kernel) i)

theorem twist_ne (a : Label) : a.twist ≠ 0 := by rw [twist_pow]; exact pow_ne_zero _ q_ne

theorem bb_ne (i j : I) : 1 - b i * b j ≠ 0 := by
  rw [sub_ne_zero, b_pow, b_pow, ← pow_add, ne_comm, Ne, q_prim.pow_eq_one_iff_dvd]
  omega

theorem paired (a : Label) (ha : a ≠ rho) (i : I) (hi : Adj (nb i) a) :
    ∃ j, i ≠ j ∧ edge i j ∧ b i ≠ b j ∧ u a = b i * b j ∧
      ∀ k, Adj (nb k) a → k = i ∨ k = j := by
  have check : ∀ a, a ≠ rho → ∀ i, Adj (nb i) a →
      ∃ j, i ≠ j ∧ edge i j ∧ (1 + 4 * h i) % 32 ≠ (1 + 4 * h j) % 32 ∧
        exponent a % 32 = (exponent rho + (1 + 4 * h i + (1 + 4 * h j))) % 32 ∧
        ∀ k, Adj (nb k) a → k = i ∨ k = j := by decide +kernel
  obtain ⟨j, n, e, p, l, f⟩ := check a ha i hi
  refine ⟨j,n,e,?_,?_,f⟩
  · rw [b_pow, b_pow, qmod, qmod (1 + 4 * h j)]
    exact fun e ↦ p (q_prim.injOn_pow (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) e)
  · rw [u, div_eq_iff (twist_ne _), mul_comm _ rho.twist, twist_pow, twist_pow,
      b_pow, b_pow, ← pow_add, ← pow_add, qmod (exponent a), l, ← qmod]


def dims (a : Label) : Quad :=
  ⟨(coeff a).1,(coeff a).2.1,(coeff a).2.2.1,(coeff a).2.2.2⟩

theorem eval_dims (a : Label) : eval (dims a) = dim a := by simp [eval, dims, dim_eq]

theorem weight_dim (i : I) : weight i * (dim rho : ℂ) = dim (nb i) := by
  have h := congrArg eval ((show ∀ i, w i * dims rho = (⟨4,0,0,0⟩ : Quad) * dims (nb i)
    by decide +kernel) i)
  rw [eval_mul, eval_mul, eval_dims, eval_dims, show eval ⟨4,0,0,0⟩ = 4 by simp [eval]] at h
  unfold weight
  linear_combination h / 4

theorem weight_ne (i : I) : weight i ≠ 0 := by
  intro hi
  have e := weight_dim i
  rw [hi, zero_mul] at e
  exact (Complex.ofReal_ne_zero.mpr (dim_pos _).ne') e.symm

theorem ζ_rel : ζ ^ 2 = (x : ℂ) * ζ - 1 := by
  rw [x_eq]
  linear_combination ζ_eight

theorem δ_eq : δ * q = ζ - 1 := by
  unfold δ
  rw [sub_mul, inv_mul_cancel₀ q_ne, ← sq, q_sq]

theorem δ_sq : δ ^ 2 = (x : ℂ) - 2 := by
  apply mul_right_cancel₀ (ζ_primitive.ne_zero (by decide))
  rw [← q_sq, ← mul_pow, δ_eq, q_sq]
  linear_combination ζ_rel

/- Multiplication by ζ on pairs representing a + bζ. -/
private def zz : ℕ → Quad × Quad
  | 0 => (1,0)
  | n+1 => let r := zz n; (-r.2, r.1 + (⟨0,1,0,0⟩ : Quad) * r.2)

private theorem val_zz (n : ℕ) : eval (zz n).1 + eval (zz n).2 * ζ = ζ ^ n := by
  induction n with
  | zero => simp [zz]
  | succ n ih =>
    rw [pow_succ, ← ih, zz]
    simp only [eval_neg, eval_add, eval_mul, show eval ⟨0,1,0,0⟩ = x by simp [eval]]
    linear_combination -eval (zz n).2 * ζ_rel

private def shift (a : Quad) (n : ℕ) : Quad × Quad :=
  (a * (zz (n % 16)).1, a * (zz (n % 16)).2)

private def val (r : Quad × Quad) := eval r.1 + eval r.2 * ζ

private theorem val_shift (a : Quad) (n : ℕ) : val (shift a n) = eval a * ζ ^ n := by
  have e : ζ ^ n = ζ ^ (n % 16) := by
    conv => lhs; rw [← Nat.mod_add_div n 16, pow_add, pow_mul, ζ_primitive.pow_eq_one, one_pow, mul_one]
  rw [e, ← val_zz]
  simp [val, shift, mul_add, mul_assoc]

private theorem val_add (r s : Quad × Quad) : val (r + s) = val r + val s := by
  simp [val]
  ring

theorem cross_eq (i j : I) :
    (1 - b i * b j) * cross i j =
      δ * q * H i * H j * ((if i = j then 1 else 0) + weight j) := by
  have check : ∀ (i j : I), let n := h i + h j
    let a := w j + (if i = j then (⟨4,0,0,0⟩ : Quad) else 0)
    shift (c i j) 0 + shift a n = shift (c i j) (1 + 2*n) + shift a (1+n) := by decide +kernel
  have e := congrArg val (check i j)
  simp only [val_add, val_shift, eval_add, pow_zero, mul_one, pow_add, pow_one,
    pow_mul] at e
  unfold b cross weight
  rw [δ_eq]
  rw [show q * H i ^ 2 * (q * H j ^ 2) = ζ * (H i)^2 * (H j)^2 by rw [← q_sq]; ring]
  unfold H
  split <;> rename_i he <;>
    simp [he, show eval ⟨4,0,0,0⟩ = 4 by simp [eval]] at e ⊢ <;> linear_combination e / 4

theorem ratio_eq (i j : I) : eval (ratio i j) * (b i * b j) = b i ^ 2 + b j ^ 2 := by
  have check : ∀ i j, shift (ratio i j) (2*h i + 2*h j) =
    shift 1 (4*h i) + shift 1 (4*h j) := by decide +kernel
  have e := congrArg val (check i j)
  simp only [val_add, val_shift, eval_one, one_mul, pow_add, mul_comm 2 (h _),
    mul_comm 4 (h _), pow_mul] at e
  unfold b H
  linear_combination q^2 * e

/-- The coefficient of the original path in a crossing on a pair. -/
def diag (i j : I) := δ * b j / (b j - b i)

theorem spin_diag (i j : I) (e : edge i j) (ne : b i ≠ b j) :
    (diag i j * (diag i j - δ)) • (spin i * spin i + spin i * spin i) +
      (1 + diag i j * (δ - diag i j)) • (spin i * spin j + spin j * spin i) = 0 := by
  have hn := sub_ne_zero.mpr ne.symm
  let a := b i * b j / (b j - b i)^2
  have h1 : diag i j * (diag i j - δ) = a * ((x : ℂ) - 2) := by
    rw [← δ_sq]
    unfold diag a
    field_simp
    ring
  have h2 : 1 + diag i j * (δ - diag i j) = -a * ((x : ℂ) - eval (ratio i j)) := by
    rw [show δ - diag i j = -(diag i j - δ) by ring, mul_neg, h1]
    unfold a
    field_simp
    linear_combination -ratio_eq i j
  rw [h1, h2, spin_sq, mul_smul, mul_smul, spin_pairs i j e]
  module

end CatLib.WZW.SymplecticFour.Spin
