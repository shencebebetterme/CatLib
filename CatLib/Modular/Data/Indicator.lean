/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, ModularData/FSExponent, Lean 4.35.
-/
module

public import CatLib.Modular.Data.Integrality
public import CatLib.Analysis.Phases
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Detecting twist periods with Bantay sums

The dimension-weighted sum of the Bantay numerators factors through pairs
of labels. Equality with the square of the global dimension detects every
twist ratio, even when some of the dimensions are negative. We apply
`CatLib.phases_eq_one_of_sum_eq_mass` to the pairs after embedding the
algebraic scalars in the complex numbers.
-/

@[expose] public section
noncomputable section
namespace ModularData

open Finset
open scoped ComplexConjugate

variable {I k : Type*} [Fintype I] [Field k]

/-- The numerator in the higher indicator formula of Bantay and
Ng–Schauenburg, with the ratio of twists taken in the order of the inputs. -/
def bantaySum (N : I → I → I → ℕ) (d θ : I → k) (n : ℕ) (z : I) : k :=
  ∑ x, ∑ y, (N x y z : k) * (θ x / θ y) ^ n * (d x * d y)

variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {d θ : I → k}

/-- Weighting by dimensions eliminates the fusion coefficients. -/
theorem sum_bantaySum_mul_dim
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z) (θ : I → k) (n : ℕ) :
    ∑ z, bantaySum N d θ n z * d z =
      ∑ x, ∑ y, (d x * d y) ^ 2 * (θ x / θ y) ^ n := by
  simp only [bantaySum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ z, d x * d y * (θ x / θ y) ^ n * ((N x y z : k) * d z) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← mul_sum, ← hmul]; ring

/-- A common period gives the dimensions label by label, over any field. -/
theorem bantaySum_of_pow_eq_one
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hddual : ∀ x, d (dual x) = d x)
    {n : ℕ} (hθ : ∀ x, θ x ^ n = 1) (z : I) :
    bantaySum N d θ n z = (∑ x, d x ^ 2) * d z := by
  rw [bantaySum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ y, d x * ((N z (dual x) y : k) * d y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [div_pow, hθ x, hθ y, div_one, mul_one, hcomm x y z, hfrob y x z]
      ring
    _ = _ := by rw [← mul_sum, ← hmul, hddual]; ring

/-- With nonzero real dimensions a single trace identity forces all twist
ratios to have the given period. -/
theorem div_pow_eq_one_of_bantay_mass {d θ : I → ℂ}
    (hd : ∀ x, d x ≠ 0) (hdreal : ∀ x, conj (d x) = d x)
    (hθ : ∀ x, ‖θ x‖ = 1) {n : ℕ}
    (h : ∑ x, ∑ y, (d x * d y) ^ 2 * (θ x / θ y) ^ n = (∑ x, d x ^ 2) ^ 2)
    (x y : I) : (θ x / θ y) ^ n = 1 := by
  let w : I × I → ℝ := fun p => ‖d p.1 * d p.2‖ ^ 2
  let u : I × I → ℂ := fun p => (θ p.1 / θ p.2) ^ n
  have hw (p : I × I) : (w p : ℂ) = (d p.1 * d p.2) ^ 2 := by
    dsimp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_mul,
      hdreal, hdreal, sq]
  refine CatLib.phases_eq_one_of_sum_eq_mass (w := w) (z := u)
    (fun p => sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (hd _) (hd _))))
    (fun p => by simp only [u, norm_pow, norm_div, hθ, div_one, one_pow]) ?_ (x,y)
  simp only [hw, Fintype.sum_prod_type, u]
  rw [h, sq (∑ x, d x ^ 2), sum_mul]
  exact sum_congr rfl fun _ _ => by simp only [mul_sum, mul_pow]

variable [CharZero k]

/-- A single dimension-weighted indicator detects the period. No assumption
on a sign of the dimensions or the existence of a categorification is used. -/
theorem sum_bantaySum_mul_dim_eq_iff
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x)
    (hθ : ∀ x, IsOfFinOrder (θ x)) (hθ1 : θ one = 1) (n : ℕ) :
    (∑ z, bantaySum N d θ n z * d z) = (∑ x, d x ^ 2) ^ 2 ↔ ∀ x, θ x ^ n = 1 := by
  classical
  rw [sum_bantaySum_mul_dim hmul]
  constructor
  · intro h x
    let K := algebraicClosure ℚ k
    have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ k
    let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have hd0 : d ≠ 0 := fun e => hd one (congrFun e one)
    let D : I → K := fun i => ⟨d i, mem_algebraicClosure_iff'.mpr
      ((isIntegral_of_mul_eq_sum hmul hd0 i).tower_top (A := ℚ))⟩
    let T : I → K := fun i => ⟨θ i, mem_algebraicClosure_iff'.mpr
      (IsIntegral.of_pow (orderOf_pos_iff.mpr (hθ i)) (by rw [pow_orderOf_eq_one]; exact isIntegral_one))⟩
    have hD (i) : σ (D i) ≠ 0 :=
      (map_ne_zero σ).mpr fun e => hd i (congrArg Subtype.val e)
    have hm (i j) : σ (D i) * σ (D j) = ∑ l, (N i j l : ℂ) * σ (D l) := by
      have e : D i * D j = ∑ l, (N i j l : K) * D l :=
        Subtype.ext (by simpa [D] using hmul i j)
      rw [← map_mul, e, map_sum]
      exact sum_congr rfl fun _ _ => by rw [map_mul, map_natCast]
    have hr (i) : conj (σ (D i)) = σ (D i) := by
      have e := conj_apply_eq_apply_dual (χ := fun i => σ (D i)) hdual hfrob hcomm hm
        (fun h0 => hD one (congrFun h0 one)) i
      exact e.trans (congrArg σ (show D (dual i) = D i from Subtype.ext (hddual i)))
    have ht (i) : ‖σ (T i)‖ = 1 := by
      have e : T i ^ orderOf (θ i) = 1 := Subtype.ext (by simp [T, pow_orderOf_eq_one])
      exact Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow, e, map_one]) (orderOf_pos_iff.mpr (hθ i)).ne'
    have mass : ∑ i, ∑ j, (D i * D j) ^ 2 * (T i / T j) ^ n = (∑ i, D i ^ 2) ^ 2 :=
      Subtype.ext (by simpa [D, T] using h)
    have e := div_pow_eq_one_of_bantay_mass (d := fun i => σ (D i)) (θ := fun i => σ (T i))
      (n := n) hD hr ht (by simpa using congrArg σ mass) x one
    rw [show T one = 1 from Subtype.ext hθ1, map_one, div_one] at e
    have power : T x ^ n = 1 := σ.toRingHom.injective (by simpa using e)
    simpa [T] using congrArg Subtype.val power
  · intro h
    rw [sq (∑ x, d x ^ 2), sum_mul]
    exact sum_congr rfl fun _ _ => by simp only [div_pow, h, div_one, mul_one, mul_sum, mul_pow]

/-- The labelwise period test for the Bantay formula. -/
theorem bantaySum_eq_iff_pow_eq_one
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x)
    (hθ : ∀ x, IsOfFinOrder (θ x)) (hθ1 : θ one = 1) (n : ℕ) :
    (∀ z, bantaySum N d θ n z = (∑ x, d x ^ 2) * d z) ↔ ∀ x, θ x ^ n = 1 := by
  refine ⟨fun h => (sum_bantaySum_mul_dim_eq_iff hdual hfrob hcomm hmul hd hddual hθ hθ1 n).mp ?_,
    fun h z => bantaySum_of_pow_eq_one hfrob hcomm hmul hddual h z⟩
  rw [sq (∑ x, d x ^ 2), mul_sum]
  exact sum_congr rfl fun z _ => by rw [h z, sq, mul_assoc]

end ModularData
