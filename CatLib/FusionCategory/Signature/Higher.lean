/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:08:47 +08:00
-/
module

public import CatLib.Modular.LinearGalois
public import CatLib.Modular.IntegralGaussIndex
public import CatLib.FusionCategory.Signature.Intrinsic
public import CatLib.FusionCategory.Dimension.Casimir

/-! # Higher central charges from the categorical signature -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def phase (x : ℂ) := x / (‖x‖ : ℂ)

theorem phase_mul (x y : ℂ) : phase (x*y) = phase x * phase y := by
  rw [phase,phase,phase,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem phase_torsion {x : ℂ} (h : IsOfFinOrder x) : phase x = x := by
  rw [phase,Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one x) h.orderOf_pos.ne',
    Complex.ofReal_one,div_one]

theorem phase_pos {a : ℝ} (h : 0 < a) : phase a = 1 := by
  rw [phase,Complex.norm_real,Real.norm_of_nonneg h.le,div_self (Complex.ofReal_ne_zero.mpr h.ne')]

theorem phase_action {x : ℂ} (h : Positive x) (σ : ℂ ≃+* ℂ) :
    phase (σ (root x)) = ((sign σ x : ℤ) : ℂ) := by
  rw [h.action,phase_mul]
  have hr : phase (root (σ x)) = 1 := by
    obtain ⟨a,ha,e⟩ := h σ
    rw [e,root,Complex.ofReal_re]
    exact phase_pos (Real.sqrt_pos.mpr ha)
  rw [hr,mul_one]
  rcases Int.units_eq_one_or (sign σ x) with e|e <;> simp [phase,e]

theorem phase_ratio {x : ℂ} (h : Positive x) (σ : ℂ ≃+* ℂ) :
    phase (x / σ x) = 1 := by
  obtain ⟨a,ha,ea⟩ := h.real
  obtain ⟨b,hb,eb⟩ := h σ
  rw [eb,ea,← Complex.ofReal_div]
  exact phase_pos (div_pos ha hb)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "δ" => (‖ribbonGaussSum r‖ : ℂ)
local notation "t" => twistScalar ℂ r
local notation "ξ" => multiplicativeCentralCharge r
local notation "u" => fusionUnitClass (C := C) ℂ

/-- At nonnegative indices the signed central charge recovers the phase
of the natural-indexed Gauss sum. -/
theorem higherCentralCharge_natCast (n : ℕ) :
    higherCentralCharge r n = phase (higherGaussSum r n) := by
  rw [higherCentralCharge, integerGaussSum_natCast, phase]

theorem dim_eq : intrinsic C = D := intrinsic_eq_spherical
  (fun i => drinfeldIso i.rep) r.toBraidingTwist.toPivotal r.isSpherical

include hm

theorem root_eq : root (intrinsic C) = δ := by
  have e : δ^2 = D := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  rw [dim_eq r,← e,root,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

private theorem conjugate_charge_torsion (σ : ℂ ≃+* ℂ) : IsOfFinOrder (σ ξ) :=
  (centralCharge_torsion r hm).mono (orderOf_map_dvd σ.toMonoidHom _)

theorem gauss_eq_root_mul_charge : ribbonGaussSum r = root (intrinsic C) * ξ := by
  rw [root_eq r hm, multiplicativeCentralCharge, mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm)))]

theorem charge_mem : ξ ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (centralCharge_torsion r hm).orderOf_pos
  rw [pow_orderOf_eq_one]
  exact isIntegral_one

theorem gauss_mem : ribbonGaussSum r ∈ algebraicClosure ℚ ℂ := by
  rw [gauss_eq_root_mul_charge r hm]
  exact (algebraicClosure ℚ ℂ).mul_mem (root_mem C) (charge_mem r hm)

/-- The conjugate of the first Gauss sum has a positive real factor and
a torsion factor. This uses modularity alone, with no positivity assumption
on the dimensions of individual simple objects. -/
theorem conjugate_gauss (σ : ℂ ≃+* ℂ) :
    σ (ribbonGaussSum r) =
      root (σ (intrinsic C)) * (((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ) := by
  rw [gauss_eq_root_mul_charge r hm, map_mul, (positive C).action, mul_comm _ (root _), mul_assoc]

theorem conjugate_gauss_norm (σ : ℂ ≃+* ℂ) :
    (‖σ (ribbonGaussSum r)‖ : ℂ) = root (σ (intrinsic C)) := by
  have h := conjugate_charge_torsion r hm σ
  have n : ‖((sign σ (intrinsic C) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (sign σ (intrinsic C)) with e|e <;> simp [e]
  rw [conjugate_gauss r hm, norm_mul, norm_mul, n,
    Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one _) h.orderOf_pos.ne',
    one_mul, mul_one, root, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

local notation "A" => algebraicClosure ℚ ℂ

omit hm in
/-- For a modular representative the denominator of the Witt signature
is also the absolute value of the conjugate Gauss sum. -/
theorem algebraicCat_gauss (g : A ≃ₐ[ℚ] A)
    (X : Witt.Model ℂ) [Fintype (SimpleClass X.C)] (s : RibbonStructure X.C) :
    (((algebraicCat g (Witt.classOf X)).toMul : ℤ) : ℂ) =
      (g ⟨_, root_mem X.C⟩ : ℂ) /
        (‖(g ⟨_, gauss_mem s (s.isModular_iff_isMugerNondegenerate.mpr X.nd)⟩ : ℂ)‖ : ℂ) := by
  obtain ⟨σ,h⟩ := extend_algebraicNumbers_aut g.toRingEquiv
  change ∀ z : A, σ z = ↑(g z) at h
  rw [algebraicCat_class, ← h, ← h, ← h]
  exact congrArg (_ / ·) (conjugate_gauss_norm s
    (s.isModular_iff_isMugerNondegenerate.mpr X.nd) σ).symm

theorem phase_gauss (σ : ℂ ≃+* ℂ) :
    phase (σ (ribbonGaussSum r)) = ((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ := by
  rw [phase, conjugate_gauss_norm r hm, conjugate_gauss r hm,
    mul_div_cancel_left₀ _ (((positive C).conjugate σ).nonzero)]

/-- The normalized conjugate is a root of unity, even when the field
automorphism does not commute with complex conjugation. -/
theorem normalized_gauss_torsion (σ : ℂ ≃+* ℂ) :
    IsOfFinOrder (σ (ribbonGaussSum r) / root (σ (intrinsic C))) := by
  rw [← conjugate_gauss_norm r hm]
  change IsOfFinOrder (phase _)
  rw [phase_gauss r hm]
  exact ((Units.isOfFinOrder_val.mpr (isOfFinOrder_of_finite (sign σ (intrinsic C)))).mono
    (orderOf_map_dvd (Int.castRingHom ℂ).toMonoidHom _)).mul (conjugate_charge_torsion r hm σ)

omit hm [Fintype (SimpleClass C)] in
private theorem vacuum_row (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (r.sMatrix ℂ i j / d i) = r.sMatrix ℂ (π i) j / d (π i)) (i : L) :
    σ (d i) = r.sMatrix ℂ (π u) i / d (π u) := by
  simpa only [sMatrix_vacuum_over, ribbonDimension_vacuum, div_one] using move u i

/-- The Galois image of the vacuum is the unique normalized row giving
the conjugate dimension character. -/
theorem unique_vacuum (σ : ℂ ≃+* ℂ) :
    ∃! j : L, ∀ i, σ (d i) = r.sMatrix ℂ j i / d j := by
  obtain ⟨π, move, _⟩ := ribbon_galois_twist_ratios r hm σ
  have hu := vacuum_row r σ π move
  refine ⟨π u, hu, fun j hj => ?_⟩
  apply eq_of_rows_on_line (isUnit_sMatrix_over ℂ r hm)
    (a := d j) (b := d (π u)) (v := fun i => σ (d i))
  · intro i
    rw [hj, mul_div_cancel₀ _ (ribbonSimpleDimension_ne_zero _ _)]
  · intro i
    rw [hu, mul_div_cancel₀ _ (ribbonSimpleDimension_ne_zero _ _)]

theorem vacuum {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (r.sMatrix ℂ i j / d i) = r.sMatrix ℂ (π i) j / d (π i)) :
    t (π u) = γ / σ (σ γ) := by
  have h := ribbon_galois_normalized_twists r hm hc σ π move u
  have gn : γ ≠ 0 := by
    intro e
    have ne := multiplicativeCentralCharge_norm r hm
    rw [← hc,e] at ne
    norm_num at ne
  rw [twistScalar_vacuum_over,one_div,map_inv₀,map_inv₀,eq_div_iff gn] at h
  rw [← h,mul_comm,div_eq_mul_inv]

/-- The distinguished row determines the twist independently of the
chosen permutation of all simples. -/
theorem vacuum_of_row {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) {j : L}
    (row : ∀ i, σ (d i) = r.sMatrix ℂ j i / d j) : t j = γ / σ (σ γ) := by
  obtain ⟨π, move, _⟩ := ribbon_galois_twist_ratios r hm σ
  rw [(unique_vacuum r hm σ).unique row (vacuum_row r σ π move)]
  exact vacuum r hm hc σ π move

/-- The signed Gauss sum, expressed using just the distinguished row. -/
theorem integer_gauss_formula (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) {j : L}
    (row : ∀ i, σ (d i) = r.sMatrix ℂ j i / d j) :
    integerGaussSum r n =
      σ (ribbonGaussSum r) * (intrinsic C / σ (intrinsic C)) * t j ^ n := by
  obtain ⟨π, move, eq⟩ := integerGaussSum_galois r hm σ n inv
  rw [(unique_vacuum r hm σ).unique row (vacuum_row r σ π move), dim_eq r]
  simpa only [one_mul, integerGaussSum_one] using eq 1

/-- Ng–Rowell–Wang–Zhang, Theorem 4.1, with arbitrary integer index.
The inverse action need only be checked on the individual twists. -/
theorem higher_integer_formula {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) :
    higherCentralCharge r n =
      ((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ * (γ / σ (σ γ)) ^ n := by
  obtain ⟨j, row, _⟩ := unique_vacuum r hm σ
  have pow : IsOfFinOrder (t j ^ n) := by
    change IsOfFinOrder ((Vafa.twistUnit ℂ r j : ℂ) ^ n)
    rw [← Units.val_zpow_eq_zpow_val]
    exact Units.isOfFinOrder_val.mpr (Vafa.twistUnit_isOfFinOrder ℂ r j).zpow
  change phase (integerGaussSum r n) = _
  rw [integer_gauss_formula r hm σ n inv row, phase_mul, phase_mul, phase_gauss r hm,
    phase_ratio (positive C), mul_one, phase_torsion pow, vacuum_of_row r hm hc σ row]

theorem higher_formula {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (n : ℕ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) :
    higherCentralCharge r n = ((sign σ (intrinsic C) : ℤ) : ℂ) * σ ξ * (γ^n / σ (σ (γ^n))) := by
  simpa only [zpow_natCast, div_pow, map_pow] using
    higher_integer_formula r hm hc σ n (by simpa only [zpow_natCast] using inv)

/-- Theorem 4.4, expressed using the direct cyclotomic action. -/
theorem higher_direct {γ : ℂ} (hc : γ^3 = ξ) (σ : ℂ ≃+* ℂ) (n : ℤ)
    (act : ∀ i : L, σ (t i) = t i ^ n) :
    higherCentralCharge r n = ((sign σ.symm (intrinsic C) : ℤ) : ℂ) * σ.symm ξ * (σ γ / σ.symm γ) := by
  have inv (i : L) : σ.symm (t i) ^ n = t i := by
    rw [← map_zpow₀,← act,σ.symm_apply_apply]
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r hm σ.symm
  have e := act (π u)
  rw [vacuum r hm hc σ.symm π move,map_div₀,σ.apply_symm_apply] at e
  rw [higher_integer_formula r hm hc σ.symm n inv, ← e]

omit hm in
/-- To test the inverse action on all twists, it suffices to check the
action on one primitive root of the twist level. -/
theorem inverse_on_twists (σ : ℂ ≃+* ℂ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (ribbonTwistLevel r))
    {m n : ℤ} (inv : m * n ≡ 1 [ZMOD (ribbonTwistLevel r : ℤ)]) (act : σ ζ = ζ ^ m) :
    ∀ i : L, σ (t i) ^ n = t i := by
  have pos := ribbonTwistLevel_pos r
  let : NeZero (ribbonTwistLevel r) := ⟨pos.ne'⟩
  intro i
  obtain ⟨j, _, e⟩ := hz.eq_pow_of_pow_eq_one ((ribbonTwistLevel_dvd_iff r _).mp dvd_rfl i)
  rw [← e, map_pow, act, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← mul_assoc,
    mul_right_comm, zpow_mul, zpow_eq_of_period (hz.ne_zero pos.ne') hz.pow_eq_one inv,
    zpow_one, zpow_natCast]

omit hm in
/-- The higher charge as an expression in algebraic numbers and the Witt
signature, for any primitive generator and either sign of the index. -/
theorem higher_algebraic_formula (g : A ≃ₐ[ℚ] A) (X : Witt.Model ℂ)
    [Fintype (SimpleClass X.C)] (s : RibbonStructure X.C)
    {ζ γ : A} (hz : IsPrimitiveRoot (ζ : ℂ) (ribbonTwistLevel s))
    (hc : (γ : ℂ)^3 = multiplicativeCentralCharge s) {m n : ℤ}
    (inv : m * n ≡ 1 [ZMOD (ribbonTwistLevel s : ℤ)]) (act : (g ζ : ℂ) = (ζ : ℂ) ^ m) :
    higherCentralCharge s n =
      (((algebraicCat g (Witt.classOf X)).toMul : ℤ) : ℂ) *
        (g ⟨_, charge_mem s (s.isModular_iff_isMugerNondegenerate.mpr X.nd)⟩ : ℂ) *
        ((γ : ℂ) / (g (g γ) : ℂ)) ^ n := by
  obtain ⟨σ,h⟩ := extend_algebraicNumbers_aut g.toRingEquiv
  change ∀ z : A, σ z = ↑(g z) at h
  rw [algebraicCat_eq_cat σ g h, cat_class, ← h, ← h, ← h]
  exact higher_integer_formula s (s.isModular_iff_isMugerNondegenerate.mpr X.nd) hc σ n
    (inverse_on_twists s σ hz inv ((h ζ).trans act))

end CatLib.Signature
