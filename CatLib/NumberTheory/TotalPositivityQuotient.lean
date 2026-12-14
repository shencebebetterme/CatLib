module

public import CatLib.NumberTheory.TotalPositivitySum
import Mathlib.Order.Preorder.Finite

/-! # Quotients and torsion of totally positive algebraic elements -/

@[expose] public section
namespace CatLib.IsTotallyPositiveAlgebraic

variable {k : Type*} [Field k] [CharZero k] {x y : k}

/-- The quotient `x / y` is positive under every complex embedding of the
algebraic part of the ground field. -/
theorem div (hx : IsTotallyPositiveAlgebraic x) (hy : IsTotallyPositiveAlgebraic y) :
    IsTotallyPositiveAlgebraic (x / y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨(algebraicClosure ℚ k).div_mem a b, fun σ => ?_⟩
  obtain ⟨r,hr,er⟩ := ha σ
  obtain ⟨s,hs,es⟩ := hb σ
  refine ⟨r / s, div_pos hr hs, ?_⟩
  change σ (⟨x,a⟩ / ⟨y,b⟩) = _
  rw [map_div₀, er, es, Complex.ofReal_div]

/-- A totally positive algebraic element satisfying `x ^ n = 1` for
nonzero `n` must be one. Only the algebraic subfield is embedded into ℂ. -/
theorem eq_one_of_pow_eq_one (hx : IsTotallyPositiveAlgebraic x) {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  obtain ⟨a,ha⟩ := hx
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨r,hr,er⟩ := ha σ
  have he : (⟨x,a⟩ : algebraicClosure ℚ k) ^ n = 1 := Subtype.ext h
  have hp := congrArg σ he
  rw [map_pow, map_one, er, ← Complex.ofReal_pow, Complex.ofReal_eq_one] at hp
  have e : r = 1 := (pow_left_inj₀ hr.le zero_le_one hn).mp (hp.trans (one_pow _).symm)
  rw [e, Complex.ofReal_one, ← map_one σ] at er
  exact congrArg Subtype.val (σ.injective er)

/-- If multiplication by a totally positive `x` preserves a finite set
containing `x`, the powers of `x` repeat and `x = 1`. -/
theorem eq_one_of_finite (hx : IsTotallyPositiveAlgebraic x) {s : Set k}
    (hs : s.Finite) (h : x ∈ s) (hm : ∀ y ∈ s, y * x ∈ s) : x = 1 := by
  have mem (n : ℕ) : x ^ (n + 1) ∈ s := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ]; exact hm _ ih
  obtain ⟨m,n,lt,e⟩ := hs.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => x ^ (n + 1)) mem
  apply hx.eq_one_of_pow_eq_one (Nat.sub_pos_of_lt lt).ne'
  apply mul_left_cancel₀ (pow_ne_zero (m + 1) hx.ne_zero)
  rw [← pow_add, show m + 1 + (n - m) = n + 1 by omega, ← e, mul_one]

end CatLib.IsTotallyPositiveAlgebraic
