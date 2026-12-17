/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:28:04 +08:00
-/
module

public import CatLib.Modular.WZW.Dynkin
public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Drinfeld–Jimbo parameters at integral WZW levels

Mathlib's Cartan matrix has the root on the row and coroot on the column.
The relation for `Kᵢ Eⱼ Kᵢ⁻¹` uses the coroot on the row, so we transpose
once when forming the quantum datum. The WZW parameter uses
`D = lacing`, `κ = k + h∨`, `q = exp(πi/(Dκ))`. Thus the order of
`qᵢ²` is `κ` on long roots and `Dκ` on short ones.

See Bakalov–Kirillov §3.3 and Sawin, *Quantum groups at roots of unity
and modularity*, §§1–2. This module constructs the Drinfeld–Jimbo
presentation. The Lusztig specialization requires divided powers too.
-/

@[expose] public section
namespace CatLib.WZW.DynkinType

/-- The matrix `⟨αᵢ, αⱼ∨⟩` in Mathlib's node order. -/
def cartan : (t : DynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n _ => CartanMatrix.A n
  | .B n _ => CartanMatrix.B n
  | .C n _ => CartanMatrix.C n
  | .D n _ => CartanMatrix.D n
  | .E₆ => CartanMatrix.E 6
  | .E₇ => CartanMatrix.E 7
  | .E₈ => CartanMatrix.E 8
  | .F₄ => CartanMatrix.F₄
  | .G₂ => CartanMatrix.G₂

theorem cartan_diag (t : DynkinType) (i : Fin t.rank) : t.cartan i i = 2 := by
  cases t <;> simp [cartan, CartanMatrix.A]

theorem cartan_nonpos (t : DynkinType) : ∀ i j, i ≠ j → t.cartan i j ≤ 0 := by
  cases t with
  | A n _ => exact CartanMatrix.A_apply_le_zero_of_ne n
  | B n _ => exact CartanMatrix.B_off_diag_nonpos n
  | C n _ => exact CartanMatrix.C_off_diag_nonpos n
  | D n _ => exact CartanMatrix.D_off_diag_nonpos n
  | E₆ | E₇ | E₈ => exact CartanMatrix.E_off_diag_nonpos _
  | F₄ => exact CartanMatrix.F₄_off_diag_nonpos
  | G₂ => exact CartanMatrix.G₂_off_diag_nonpos

/-- The symmetrizer `dᵢ = D(αᵢ,αᵢ)/2`, normalizing long roots to squared
length two in the WZW form. -/
def d : (t : DynkinType) → Fin t.rank → ℕ
  | .B n _ => fun i => if i.val + 1 = n then 1 else 2
  | .C n _ => fun i => if i.val + 1 = n then 2 else 1
  | .F₄ => ![2, 2, 1, 1]
  | .G₂ => ![3, 1]
  | _ => fun _ => 1

theorem d_eq_one_or_lacing (t : DynkinType) : ∀ i, t.d i = 1 ∨ t.d i = t.lacing := by
  cases t with
  | B | C => intro i; simp only [d, lacing]; split <;> simp
  | F₄ | G₂ => decide
  | _ => intro i; exact Or.inl rfl

theorem d_pos (t : DynkinType) (i : Fin t.rank) : 0 < t.d i := by
  rcases t.d_eq_one_or_lacing i with h | h <;> rw [h]
  · decide
  · exact t.lacing_pos

theorem d_dvd_lacing (t : DynkinType) (i : Fin t.rank) : t.d i ∣ t.lacing := by
  rcases t.d_eq_one_or_lacing i with h | h <;> simp [h]

/-- Symmetry of the simple-root form, with the coroot on the row of the
quantum Cartan matrix. -/
theorem cartan_symmetrized (t : DynkinType) : ∀ i j,
    (t.d i : ℤ) * t.cartan j i = (t.d j : ℤ) * t.cartan i j := by
  cases t with
  | A n _ => exact fun i j => congrArg ((1 : ℤ) * ·) ((CartanMatrix.A_isSymm n).apply i j)
  | D n _ => exact fun i j => congrArg ((1 : ℤ) * ·) ((CartanMatrix.D_isSymm n).apply i j)
  | B | C =>
    intro i j
    simp only [d, cartan, CartanMatrix.B, CartanMatrix.C, Matrix.of_apply]
    grind
  | _ => decide

noncomputable section

/-- The WZW parameter as a complex unit, including level zero. -/
def q (t : DynkinType) (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / ↑(t.lacing * (k + t.dualCoxeter))))
    (Complex.exp_ne_zero _)

theorem orderOf_q_sq (t : DynkinType) (k : ℕ) :
    orderOf ((t.q k : ℂ) ^ 2) = t.lacing * (k + t.dualCoxeter) := by
  let m := t.lacing * (k + t.dualCoxeter)
  have hm : 0 < m := Nat.mul_pos t.lacing_pos (Nat.add_pos_right k t.dualCoxeter_pos)
  change orderOf (Complex.exp (Real.pi * Complex.I / m) ^ 2) = m
  rw [sq, ← Complex.exp_add, ← two_mul, ← mul_div_assoc, ← mul_assoc]
  exact (Complex.isPrimitiveRoot_exp m hm.ne').eq_orderOf.symm

/-- Order of the squared parameter at a simple root. -/
theorem orderOf_param_sq (t : DynkinType) (k : ℕ) (i : Fin t.rank) :
    orderOf (((t.q k ^ t.d i : ℂˣ) : ℂ) ^ 2) =
      t.lacing / t.d i * (k + t.dualCoxeter) := by
  rw [Units.val_pow_eq_pow_val, pow_right_comm, orderOf_pow_of_dvd (t.d_pos i).ne',
    orderOf_q_sq]
  · rcases t.d_eq_one_or_lacing i with h | h
    · simp [h]
    · rw [h, Nat.div_self t.lacing_pos, one_mul, Nat.mul_div_cancel_left _ t.lacing_pos]
  · rw [orderOf_q_sq]
    exact dvd_mul_of_dvd_left (t.d_dvd_lacing i) _

theorem admissible (t : DynkinType) (k : ℕ) (i : Fin t.rank) :
    ((t.q k ^ t.d i : ℂˣ) : ℂ) ≠ ((t.q k ^ t.d i : ℂˣ) : ℂ)⁻¹ := by
  have h₁ : 1 < t.lacing / t.d i * (k + t.dualCoxeter) :=
    (t.one_lt_dualCoxeter.trans_le (Nat.le_add_left _ _)).trans_le
      (Nat.le_mul_of_pos_left _ (Nat.div_pos
        (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing i)) (t.d_pos i)))
  rw [← t.orderOf_param_sq k i] at h₁
  intro e
  have z := mul_inv_cancel₀ (t.q k ^ t.d i).ne_zero
  rw [← e, ← sq] at z
  rw [z, orderOf_one] at h₁
  exact lt_irrefl _ h₁

/-- The Drinfeld–Jimbo input at any natural level. The local parameter
for the `i`th Chevalley generators is `q ^ d i`. -/
def quantumDatum (t : DynkinType) (k : ℕ) : QuantumGroup.Datum ℂ (Fin t.rank) where
  A := t.cartan.transpose
  diag := t.cartan_diag
  offDiag_nonpos i j h := t.cartan_nonpos j i h.symm
  d := t.d
  pos := t.d_pos
  symm := t.cartan_symmetrized
  q := t.q k
  admissible := t.admissible k

/-- The exact simple-root quantum integer vanishing criterion.
The denominator of the first vanishing divided power depends on root length. -/
theorem quantumInteger_eq_zero_iff (t : DynkinType) (k : ℕ) (i : Fin t.rank) (n : ℕ) :
    quantumInteger ℂ ((t.quantumDatum k).param i) n = 0 ↔
      t.lacing / t.d i * (k + t.dualCoxeter) ∣ n := by
  let x := ((t.quantumDatum k).param i : ℂ)
  have hx : x ≠ x⁻¹ := t.admissible k i
  have hn : x ^ n ≠ 0 := pow_ne_zero _ ((t.quantumDatum k).param i).ne_zero
  rw [← t.orderOf_param_sq k i]
  change (x ^ (n : ℤ) - x ^ (-(n : ℤ))) / (x - x⁻¹) = 0 ↔ orderOf (x ^ 2) ∣ n
  rw [div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hx), sub_eq_zero, zpow_neg,
    zpow_natCast, orderOf_dvd_iff_pow_eq_one, pow_right_comm, pow_two, ← one_div, eq_div_iff hn]

end
end CatLib.WZW.DynkinType
