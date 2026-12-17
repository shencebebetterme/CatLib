/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:30:27 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Gauss
public import CatLib.Models.WZW.SymplecticFour.Local

/-! # Central charge and dimension signatures for `W(sp₆,4)`

We evaluate the categorical Gauss sum using the model's labelled
simple objects. Its absolute value is totally positive, since each
factor `2 + ξ + ξ⁻¹` becomes a squared complex norm under every
field automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- The categorical dimension is the squared absolute value of the
ribbon Gauss sum for any ribbon structure on a Witt representative. -/
theorem Witt.Model.dimension_gauss (X : Witt.Model ℂ) [Fintype (SimpleClass X.C)]
    (r : RibbonStructure X.C) :
    categoricalDimOfIso ℂ (fun i : SimpleClass X.C => drinfeldIso i.rep) =
      (‖ribbonGaussSum r‖ : ℂ) ^ 2 := by
  let p := r.toBraidingTwist.toPivotal
  rw [categoricalDimOfIso_eq_pivotal_sum ℂ p, ← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    FusionCenter.gaussSum_mul_conj r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
  apply Finset.sum_congr rfl
  intro i _
  have h : pivotalDimension ℂ p (i.repᘁ : X.C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := X.C)).symm (r.isSpherical i.rep).symm
  rw [h, pow_two]

/-- A positive real conjugate of the dimension root is the positive
dimension root of the conjugate category. -/
theorem Witt.Model.dimRoot_conjugate_of_positive (X : Witt.Model ℂ) (σ : ℂ ≃+* ℂ)
    (x : ℝ) (hx : 0 < x) (e : σ X.dimRoot = (x : ℂ)) :
    (X.conjugate σ).dimRoot = σ X.dimRoot := by
  let s := fun i : SimpleClass X.C => drinfeldIso i.rep
  have sq : categoricalDimOfIso ℂ s = X.dimRoot ^ 2 := by
    obtain ⟨r, hr, h⟩ := categoricalDimOfIso_positive_real s
    rw [X.dimRoot_eq s, h, Complex.ofReal_re, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have eq : (X.conjugate σ).dimRoot =
      (Real.sqrt (σ (categoricalDimOfIso ℂ s)).re : ℂ) := by
    rw [(X.conjugate σ).dimRoot_eq s]
    exact congrArg (fun z : ℂ => (Real.sqrt z.re : ℂ)) (conjugate_categoricalDim σ s)
  rw [eq, sq, map_pow, e, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hx.le]

namespace WZW

/-- The Schur scalar of the model twist in its Dynkin labelling. -/
theorem Model.twistScalar_eq {t : DynkinType} {k : ℕ} (m : Model t k) (a : Weight t k) :
    twistScalar ℂ (RibbonCategory.ribbon (C := m.C)) (m.labels a) = a.twist := by
  let e := m.repIso a
  apply smul_left_injective ℂ (id_nonzero (m.labels a).rep)
  dsimp only
  rw [twistScalar_smul_id]
  apply (cancel_mono e.hom).mp
  have ht := (RibbonCategory.ribbon (C := m.C)).θ.hom.naturality e.hom
  simpa only [Functor.id_map, Functor.id_obj, m.twist, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, Category.id_comp] using ht.symm

namespace SymplecticFour

private theorem norm_factor (w : ℂ) (h : ‖w‖ = 1) :
    2 + (w + w⁻¹) = (↑(‖1 + w‖ ^ 2) : ℂ) := by
  have e : w * conj w = 1 := by rw [Complex.mul_conj', h, Complex.ofReal_one, one_pow]
  rw [Complex.inv_eq_conj h, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one]
  linear_combination -e

/-- Every conjugate of the computed dimension root is positive. -/
theorem globalRoot_conjugate (σ : ℂ ≃+* ℂ) :
    ∃ a : ℝ, 0 < a ∧ σ (globalRoot : ℂ) = a := by
  have norm : ‖σ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 16)
    (by rw [← map_pow, ζ_primitive.pow_eq_one, map_one]) (by decide)
  have ix : ζ⁻¹ = -ζ ^ 7 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_succ', ζ_eight, neg_neg]
  have iy : (ζ ^ 2)⁻¹ = -ζ ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_add, ζ_eight, neg_neg]
  let a := 8 * ‖1 + σ ζ‖ ^ 2 * ‖1 + σ ζ ^ 2‖ ^ 2
  have e : σ (globalRoot : ℂ) = a := by
    unfold globalRoot a
    push_cast
    rw [x_eq, y_eq, sub_eq_add_neg, sub_eq_add_neg, ← ix, ← iy]
    simp only [map_mul, map_add, map_ofNat, map_inv₀, map_pow, norm_factor _ norm,
      norm_factor _ (show ‖σ ζ ^ 2‖ = 1 by rw [norm_pow, norm, one_pow])]
    push_cast
    rfl
  refine ⟨a, lt_of_le_of_ne (by unfold a; positivity) ?_, e⟩
  intro z
  exact (Complex.ofReal_ne_zero.mpr globalRoot_pos.ne')
    (σ.injective (e.trans (by rw [← z, Complex.ofReal_zero, map_zero])))

section
variable [Fintype (SimpleClass S)]
local notation "rS" => RibbonCategory.ribbon (C := S)

/-- The Gauss sum of the positive ribbon on the actual WZW category. -/
theorem S_gauss : ribbonGaussSum rS = ζ ^ 5 * (globalRoot : ℂ) := by
  rw [ribbonGaussSum, ← Equiv.sum_comp labels, ← weight_gauss_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [S_positive]
  exact congrArg (· * (dim i : ℂ) ^ 2) ((quantumModel (.C 3) 4).twistScalar_eq i)

theorem S_gauss_norm : ‖ribbonGaussSum rS‖ = globalRoot := by
  rw [S_gauss, norm_mul, norm_pow, ζ_primitive.norm'_eq_one (by decide), one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg globalRoot_pos.le]

/-- The multiplicative central charge is `exp(5πi/8)`. -/
theorem S_charge : multiplicativeCentralCharge rS = ζ ^ 5 := by
  rw [multiplicativeCentralCharge, S_gauss_norm, S_gauss,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr globalRoot_pos.ne')]

end

theorem S_dimension :
    categoricalDimOfIso ℂ (fun i : SimpleClass S => drinfeldIso i.rep) = (globalRoot : ℂ) ^ 2 := by
  let := SimpleClass.fintype ℂ S
  exact (Witt.Model.dimension_gauss ambient (RibbonCategory.ribbon (C := S))).trans
    (congrArg (fun x : ℝ => (x : ℂ) ^ 2) S_gauss_norm)

theorem S_dimRoot : ambient.dimRoot = globalRoot := by
  rw [ambient.dimRoot_eq (fun i : SimpleClass S => drinfeldIso i.rep),
    S_dimension, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq globalRoot_pos.le]

/-- The signature is positive at every field automorphism of `ℂ`. -/
theorem S_signature (σ : ℂ ≃+* ℂ) : (ambient.conjugate σ).dimRoot = σ ambient.dimRoot := by
  obtain ⟨a, h, e⟩ := globalRoot_conjugate σ
  exact ambient.dimRoot_conjugate_of_positive σ a h (by rw [S_dimRoot, e])

end SymplecticFour
end WZW
end CatLib
