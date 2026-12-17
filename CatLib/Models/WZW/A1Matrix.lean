/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:50:33 +08:00
-/
module

public import CatLib.Models.WZW.A1Dimension
public import CatLib.Modular.WZW.KacPeterson
import CatLib.Models.SlTwo.Orthogonality

/-! # The Kac–Peterson transform in rank one

The rank-one Weyl sum has two terms with opposite exponents. Its
normalization agrees with the discrete sine transform because both are
unitary and the scalar relating them is positive.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open LieTheory.Affine AlternatingFourier
open scoped Classical

namespace A1
private abbrev T := DynkinType.A 1

local instance : Fintype (DynkinType.A 1).WeylGroup := (DynkinType.A 1).weylFintype
local instance (k : ℕ) : Fintype ((DynkinType.A 1).LevelGroup k) := (DynkinType.A 1).groupFintype k

private theorem positive_count : T.positiveCount = 1 := by
  let : Unique T.PositiveRoot := T.positiveRootUnique rfl
  change Nat.card T.PositiveRoot = 1
  rw [Nat.card_eq_fintype_card, Fintype.card_unique]

private abbrev reflection : T.WeylGroup :=
  ⟨(T.rootPairing ℝ).coreflection (T.simpleIndex ℝ 0),
    Subgroup.subset_closure (Set.mem_range_self _)⟩

private theorem sign_reflect : sign (T.rootPairing ℝ) reflection = -1 :=
  sign_reflection _ _

private theorem action_sign (w : T.WeylGroup) (x : Fin T.rank → ℝ) :
    ((w.val x 0 : ℝ) : ℂ) = sign (T.rootPairing ℝ) w * (x 0 : ℂ) := by
  have e : x = x 0 • Pi.single 0 (1 : ℝ) := by
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  change _ = ((↑(LinearEquiv.det w.val) : ℝ) : ℂ) * _
  conv_lhs => rw [e]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.coe_det,
    ← LinearMap.det_toMatrix', Matrix.det_unique, LinearMap.toMatrix'_apply,
    Complex.ofReal_mul, mul_comm]
  rfl

private theorem sign_inj : Function.Injective (sign (T.rootPairing ℝ)) := by
  intro v w eq
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  rw [Subsingleton.elim i 0]
  apply Complex.ofReal_injective
  rw [action_sign, action_sign, eq]

private theorem reflect_neg (x : Fin T.rank → ℝ) : reflection.val x = -x := by
  funext i
  rw [Subsingleton.elim i 0, Pi.neg_apply]
  apply Complex.ofReal_injective
  rw [action_sign, sign_reflect, neg_one_mul, Complex.ofReal_neg]

private theorem weyl_sum (f : T.WeylGroup → ℂ) : (∑ w, f w) = f 1 + f reflection := by
  have ne : (1 : T.WeylGroup) ≠ reflection := by
    intro h
    have e := sign_reflect
    rw [← h, map_one] at e
    norm_num at e
  have eq : (Finset.univ : Finset T.WeylGroup) = {1, reflection} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h := sign_sq (T.rootPairing ℝ) w
    rw [← sq, sq_eq_one_iff] at h
    rcases h with h | h
    · exact Or.inl (sign_inj (h.trans (map_one _).symm))
    · exact Or.inr (sign_inj (h.trans sign_reflect.symm))
  rw [eq, Finset.sum_pair ne]

private theorem form_eq (x y : Fin T.rank → ℝ) : T.levelForm.form x y = x 0 * y 0 * 2 := by
  have expand (v : Fin T.rank → ℝ) : v = v 0 • Pi.single 0 (1 : ℝ) := by
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  conv_lhs => rw [expand x, expand y]
  rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, T.levelForm_entry,
    T.cartan_diag]
  norm_num [DynkinType.corootScale, DynkinType.d, DynkinType.lacing, mul_assoc]

variable (k : ℕ)
private theorem shifted_coord (a : Label k) :
    a.shifted.val 0 = ((a.val 0 : ℝ) + 1) / 2 := by
  have h := T.dynkinCoordinates_apply a.shifted 0
  rw [a.coordinates_shifted, form_eq, Pi.single_eq_same, Int.cast_add, Int.cast_natCast,
    Int.cast_one, mul_one] at h
  exact (eq_div_iff two_ne_zero).mpr h.symm

private theorem pair_angle (a b : Label k) :
    ((T.levelForm.form a.shifted b.shifted / T.shiftedLevel k : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I) =
      ((Real.pi * ((a.val 0 : ℝ) + 1) * ((b.val 0 : ℝ) + 1) / ((k : ℝ) + 2) : ℝ) : ℂ) *
        Complex.I := by
  rw [form_eq, shifted_coord, shifted_coord, DynkinType.shiftedLevel,
    DynkinType.dualCoxeter_A]
  push_cast
  ring

private theorem scale_sine (z r : ℝ) :
    (-Complex.I / (r : ℂ)) * (Complex.exp (z * Complex.I) +
      -Complex.exp (-(z : ℂ) * Complex.I)) = ((2 / r * Real.sin z : ℝ) : ℂ) := by
  rw [Complex.exp_ofReal_mul_I, ← Complex.cos_sub_sin_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private theorem normalized_formula (a b : Label k) :
    T.normalizedS k a b =
      ((2 / Real.sqrt (Fintype.card (T.LevelGroup k)) *
        Real.sin (Real.pi * ((a.val 0 : ℝ) + 1) * ((b.val 0 : ℝ) + 1) /
          ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [T.normalizedS_apply, weyl_sum, positive_count, weylScale, pow_one, map_one,
    one_mul, sign_reflect, neg_one_mul, reflect_neg, LinearMap.map_neg₂,
    neg_div _ (T.levelForm.form a.shifted b.shifted),
    Complex.ofReal_neg, neg_mul]
  change (-Complex.I / _) * (Complex.exp (((T.levelForm.form a.shifted b.shifted /
    T.shiftedLevel k : ℝ) : ℂ) * _) + _) = _
  rw [pair_angle, ← neg_mul, scale_sine]

private def scale (k : ℕ) : ℝ :=
  (2 / Real.sqrt (Fintype.card (T.LevelGroup k))) / Real.sqrt (2 / ((k : ℝ) + 2))

private theorem scaled (a b : Label k) :
    T.normalizedS k a b =
      (scale k : ℂ) * (SlTwo.sineMatrix k (Weight.equivA1 k a) (Weight.equivA1 k b) : ℂ) := by
  rw [normalized_formula, SlTwo.sineMatrix_def, scale, ← Complex.ofReal_mul,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rfl

private theorem scale_one : scale k = 1 := by
  let v := Weight.vacuum T k
  let e := Weight.equivA1 k
  have h := congrArg (fun M : Matrix (Label k) (Label k) ℂ => M v v)
    (Matrix.mem_unitaryGroup_iff.mp (T.normalizedS_unitary k))
  change (_ * _ : Matrix (Label k) (Label k) ℂ) v v = _ at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have orth : (∑ i : Label k, SlTwo.sineMatrix k (e v) (e i) *
      SlTwo.sineMatrix k (e v) (e i)) = 1 := by
    rw [e.sum_comp (fun i => SlTwo.sineMatrix k (e v) i * SlTwo.sineMatrix k (e v) i),
      SlTwo.sineMatrix_orthog]
    simp
  have hs : scale k ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, ← h]
    calc
      _ = ((scale k ^ 2 * ∑ i : Label k, SlTwo.sineMatrix k (e v) (e i) *
          SlTwo.sineMatrix k (e v) (e i) : ℝ) : ℂ) := by rw [orth, mul_one]
      _ = _ := by
        rw [Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.star_apply, scaled]
        simp only [e, Complex.ofReal_mul, Complex.ofReal_pow, star_mul, Complex.star_def,
          Complex.conj_ofReal]
        ring
  have hnn : 0 ≤ scale k := by unfold scale; positivity
  exact (sq_eq_one_iff.mp hs).resolve_right (by linarith)

/-- The full WZW transform in rank one, with its positive normalization. -/
theorem normalizedS_A1 (a b : Label k) :
    (DynkinType.A 1).normalizedS k a b =
      (SlTwo.sineMatrix k (Weight.equivA1 k a) (Weight.equivA1 k b) : ℂ) := by
  rw [scaled, scale_one, Complex.ofReal_one, one_mul]

open CategoryTheory

/-- The Hopf link computed by the rank-one Racah category agrees with
the general WZW transform after multiplying by its vacuum entry. -/
theorem hopfLink_normalizedS (a b : Label k) :
    (DynkinType.A 1).normalizedS k (Weight.vacuum _ k) (Weight.vacuum _ k) *
        (RibbonCategory.ribbon (C := Category k)).sMatrix ℂ (labels k a) (labels k b) =
      (DynkinType.A 1).normalizedS k a b := by
  rw [normalizedS_A1, normalizedS_A1]
  exact normalizedS_eq k a b

end A1
end CatLib.WZW
