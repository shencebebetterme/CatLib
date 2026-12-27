/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.ModularFunctor.LinkingGaussSum
public import CatLib.ModularFunctor.TorusSurgery
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Cyclic Gauss sums and the surgery normalization

The signature-corrected surgery scalar has value `1 / D` on the empty
presentation. The Murakami–Ohtsuki–Okada normalization gives it value
`1`. The two normalizations thus differ by `D` times the nullity factor.
Here the input to the surgery scalar is the quadratic sum of the integral
matrix. We work directly with this matrix, without choosing a link.
-/

@[expose] public section
noncomputable section
open Matrix

namespace CatLib.ModularFunctor

variable {k : Type*} [Field k] {N : ℕ} [NeZero N] {q : k}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard complex root has order `N` for odd `N` and `2N` for even `N`. -/
def linkingRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((if Odd N then N else 2 * N : ℕ) : ℂ))

theorem linkingRoot_isPrimitiveRoot (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (linkingRoot N) (if Odd N then N else 2 * N) :=
  Complex.isPrimitiveRoot_exp _ (by split_ifs <;> simp [NeZero.ne N])

open ComplexConjugate in
/-- The two signs of the one-dimensional sum are complex conjugates. -/
theorem quadraticGaussSum_neg_one_eq_conj {z : ℂ} (hz : z ^ (2 * N) = 1) :
    quadraticGaussSum N z (-1 : Matrix (Fin 1) (Fin 1) ℤ) =
      conj (quadraticGaussSum N z (1 : Matrix (Fin 1) (Fin 1) ℤ)) := by
  rw [quadraticGaussSum_one_eq, quadraticGaussSum_neg_one_eq, map_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [map_zpow₀, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz
    (by simp [NeZero.ne N])), _root_.inv_zpow, ← _root_.zpow_neg, neg_mul]

/-- The modulus of the positive factor in the cyclic normalization. -/
theorem norm_quadraticGaussSum_one {z : ℂ}
    (hz : IsPrimitiveRoot z (if Odd N then N else 2 * N)) :
    ‖quadraticGaussSum N z (1 : Matrix (Fin 1) (Fin 1) ℤ)‖ = Real.sqrt N := by
  have h := congrArg (‖·‖) (quadraticGaussSum_one_mul_neg_one_of_isPrimitiveRoot hz)
  have h₂ := (quadraticGaussSum_periods (quadraticGaussSum_admissible hz)).1
  simp only [norm_mul, quadraticGaussSum_neg_one_eq_conj h₂, Complex.norm_conj,
    Complex.norm_natCast] at h
  rw [← h, Real.sqrt_mul_self (norm_nonneg _)]

/-- Convert the signature correction into a product of separate corrections
for positive and negative eigenvalues. -/
theorem surgeryScalar_eq_inertia (D a : kˣ) (m p n : ℕ) (v : k) :
    (D : k) ^ ((m : ℤ) + 1 - p - n) * surgeryScalar D a m ((n : ℤ) - p) v =
      v / (((D : k) * (a : k)) ^ p * ((D : k) / (a : k)) ^ n) := by
  simp only [surgeryScalar, Units.val_zpow_eq_zpow_val, zpow_sub₀ D.ne_zero,
    zpow_sub₀ a.ne_zero, zpow_add₀ D.ne_zero, zpow_one, _root_.zpow_neg, zpow_natCast,
    div_pow, mul_pow]
  field_simp

/-- Deloup's nullity factor, with the value on the empty presentation normalized to one. -/
theorem linkingGaussSum_eq_surgeryScalar
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N))
    (D a : kˣ) (hD : (D : k) ^ 2 = N)
    (ha : (a : k) = quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) / (D : k))
    (A : Matrix ι ι ℤ) :
    let R := A.map (Int.cast : ℤ → ℝ)
    linkingGaussSum N q A = (D : k) ^ (Fintype.card ι - R.posInertia - R.negInertia) *
      ((D : k) * surgeryScalar D a (Fintype.card ι) (-R.signature) (quadraticGaussSum N q A)) := by
  intro R
  have hp : (D : k) * (a : k) = quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    rw [ha, mul_div_cancel₀ _ D.ne_zero]
  have hn : (D : k) / (a : k) = quadraticGaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    rw [div_eq_iff a.ne_zero, ha, ← mul_div_assoc, mul_comm,
      quadraticGaussSum_one_mul_neg_one_of_isPrimitiveRoot hq, ← hD, sq,
      mul_div_cancel_right₀ _ D.ne_zero]
  have he : (Fintype.card ι : ℤ) + 1 - R.posInertia - R.negInertia =
      ((Fintype.card ι - R.posInertia - R.negInertia + 1 : ℕ) : ℤ) := by
    have := R.posInertia_add_negInertia_le
    omega
  rw [← mul_assoc, ← pow_succ, ← zpow_natCast, ← he,
    show -R.signature = (R.negInertia : ℤ) - R.posInertia from neg_sub _ _,
    surgeryScalar_eq_inertia, hp, hn]
  rfl

/-- The nullity correction disappears for nonsingular symmetric presentations. -/
theorem linkingGaussSum_eq_surgeryScalar_of_det_ne_zero
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N))
    (D a : kˣ) (hD : (D : k) ^ 2 = N)
    (ha : (a : k) = quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) / (D : k))
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) (hd : A.det ≠ 0) :
    linkingGaussSum N q A = (D : k) * surgeryScalar D a (Fintype.card ι)
      (-(A.map (Int.cast : ℤ → ℝ)).signature) (quadraticGaussSum N q A) := by
  have h := posInertia_add_negInertia_map_intCast_of_det_ne_zero hA hd
  rw [linkingGaussSum_eq_surgeryScalar hq D a hD ha, Nat.sub_sub, h,
    Nat.sub_self, pow_zero, one_mul]

end CatLib.ModularFunctor

namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory ModularFunctor
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) {N : ℕ} [NeZero N] {q : k}
  (e : SimpleClass C ≃ ZMod N)
  (hd : ∀ i, ribbonSimpleDimensionOver k r i ^ 2 = 1)
  (ht : ∀ i, twistScalar k r i = q ^ ((e i).val : ℤ) ^ 2)

/-- For pointed data of dimension one, a matrix specifies a sum over simple colours.
The framings are exponents of twists and the pairwise linking numbers are exponents
of Hopf-link entries. -/
def pointedColourSum {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Matrix ι ι ℤ) : k :=
  ∑ x : ι → SimpleClass C, ∏ i, twistScalar k r (x i) ^ A i i *
    ∏ j ∈ Finset.univ.filter (i < ·), r.sMatrix k (x i) (x j) ^ A i j

include hd ht in
/-- A cyclic labelling with quadratic twists identifies the positive categorical Gauss sum. -/
theorem positiveGaussSum_eq_cyclic :
    positiveGaussSum k r = quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  rw [quadraticGaussSum_one_eq]
  change ∑ i, twistScalar k r i * ribbonSimpleDimensionOver k r i ^ 2 = _
  exact Fintype.sum_equiv e _ _ fun i => by rw [hd, ht, mul_one, one_mul]

include hd ht in
/-- The surgery anomaly is computed from the ribbon category itself.
The square of each dimension may be `1` even for nonpositive dimensions. -/
theorem linkingGaussSum_eq_cyclic_surgeryScalar
    (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N))
    (hm : r.IsModular k) (D : kˣ)
    (hD : (D : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    let R := A.map (Int.cast : ℤ → ℝ)
    linkingGaussSum N q A = (D : k) ^ (Fintype.card ι - R.posInertia - R.negInertia) *
      ((D : k) * surgeryScalar D (surgeryAnomaly k r hm D) (Fintype.card ι) (-R.signature)
        (quadraticGaussSum N q A)) := by
  apply linkingGaussSum_eq_surgeryScalar hq
  · rw [hD]
    simp [hd, Fintype.card_congr e, ZMod.card]
  · rw [← positiveGaussSum_eq_cyclic k r e hd ht]
    rfl

end CatLib.FusionCenter
