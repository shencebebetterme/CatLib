/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:35:00 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Witt.DimensionSignature
public import CatLib.Modular.LinearGalois
public import CatLib.Modular.IntegralGaussIndex

/-! # Witt invariance of higher central charges

Ng–Schopieray–Wang, Theorem 6.1. The higher phase is determined by
the first charge and the sign of the Galois conjugate of the positive
dimension root. Both agree on Witt-equivalent pseudo-unitary categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (X : Model ℂ) [Fintype (SimpleClass X.C)] (r : RibbonStructure X.C)

theorem Model.dimRoot_gauss : X.dimRoot = (‖ribbonGaussSum r‖ : ℂ) := by
  let p := r.toBraidingTwist.toPivotal
  have h : categoricalDimOfIso ℂ (fun i : SimpleClass X.C => drinfeldIso i.rep) =
      (‖ribbonGaussSum r‖ : ℂ) ^ 2 := by
    rw [categoricalDimOfIso_eq_pivotal_sum ℂ p, ← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      FusionCenter.gaussSum_mul_conj r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
    apply Finset.sum_congr rfl
    intro i _
    have e : pivotalDimension ℂ p (i.repᘁ : X.C) = pivotalDimension ℂ p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := X.C)).symm (r.isSpherical i.rep).symm
    rw [e,pow_two]
  rw [Model.dimRoot,h,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

/-- Clearing the conjugate dimension root leaves a factor depending only
on the first charge, the automorphism and the index. -/
theorem Model.integerGaussSum_normalized (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i, σ (twistScalar ℂ r i) ^ n = twistScalar ℂ r i)
    {γ : ℂ} (root : γ^3 = multiplicativeCentralCharge r) :
    integerGaussSum r n * σ X.dimRoot =
      σ (multiplicativeCentralCharge r) * (γ / σ (σ γ)) ^ n * X.dimRoot ^ 2 := by
  have hm := r.isModular_iff_isMugerNondegenerate.mpr X.nd
  obtain ⟨π,move,h⟩ := integerGaussSum_galois r hm σ n inv
  have gn : γ ≠ 0 := by
    intro e
    have z := multiplicativeCentralCharge_norm r hm
    rw [← root,e] at z
    norm_num at z
  have eq := ribbon_galois_normalized_twists r hm root σ π move (fusionUnitClass ℂ)
  rw [twistScalar_vacuum_over,map_div₀,map_div₀,map_one,map_one,eq_div_iff gn,one_div,
    mul_comm, ← div_eq_mul_inv] at eq
  have dim : (∑ i : SimpleClass X.C, ribbonSimpleDimension r i ^ 2) = X.dimRoot ^ 2 := by
    rw [X.dimRoot_gauss r,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
      FusionCenter.gaussSum_mul_conj r hm]
  have a := h 1
  rw [one_mul,integerGaussSum_one,← eq,dim] at a
  have nz := (map_ne_zero σ).mpr X.dimRoot_ne_zero
  rw [a,multiplicativeCentralCharge,← X.dimRoot_gauss r,map_div₀,map_pow]
  field_simp

/-- The positive root has a positive real representative. -/
theorem Model.dimRoot_real_pos (A : Model ℂ) : ∃ x : ℝ, 0 < x ∧ A.dimRoot = (x : ℂ) := by
  let s := fun i : SimpleClass A.C => drinfeldIso i.rep
  obtain ⟨x,hx,e⟩ := categoricalDimOfIso_positive_real s
  rw [A.dimRoot_eq s, e, Complex.ofReal_re]
  exact ⟨_,Real.sqrt_pos_of_pos hx,rfl⟩

private theorem phase_cancel (x y : ℂ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (eq : x * (u : ℂ) = y * (v : ℂ)) :
    x / (‖x‖ : ℂ) = y / (‖y‖ : ℂ) := by
  have e := congrArg (fun z : ℂ => z / (‖z‖ : ℂ)) eq
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hv,
    Complex.ofReal_mul] at e
  rwa [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hu.ne'),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hv.ne')] at e

variable {X r} {Y : Model ℂ} [Fintype (SimpleClass Y.C)] {s : RibbonStructure Y.C}

/-- Ng–Schopieray–Wang, Theorem 6.1. Both ribbons are the canonical
positive ones. No positivity data on a Witt witness are needed. -/
theorem higherCharge_eq_of_class_eq (e : classOf X = classOf Y)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (n : ℤ)
    (cop : n.natAbs.Coprime (ribbonTwistLevel r * ribbonTwistLevel s)) :
    higherCentralCharge r n = higherCentralCharge s n := by
  obtain ⟨σ,hσ⟩ := inverse_power_automorphism
    (Nat.mul_pos (ribbonTwistLevel_pos r) (ribbonTwistLevel_pos s)) n cop
  obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
    (by decide : 0 < (3 : ℕ))
  have a := X.integerGaussSum_normalized r σ n (fun i => hσ _
    ((ribbonTwistLevel_dvd_iff r _).mp (dvd_mul_right _ _) i)) root
  have b := Y.integerGaussSum_normalized s σ n (fun i => hσ _
    ((ribbonTwistLevel_dvd_iff s _).mp (dvd_mul_left _ _) i))
    (root.trans (charge_eq_of_class_eq e hr hs))
  rw [← charge_eq_of_class_eq e hr hs] at b
  have eq : integerGaussSum r n *
      ((X.conjugate σ).dimRoot * (Y.conjugate σ).dimRoot * Y.dimRoot ^ 2) =
      integerGaussSum s n *
      ((Y.conjugate σ).dimRoot * (Y.conjugate σ).dimRoot * X.dimRoot ^ 2) := by
    rw [dimRoot_conjugate_mul σ e,dimRoot_conjugate_mul σ (X := Y) rfl,map_mul,map_mul,
      ← mul_assoc,← mul_assoc,← mul_assoc (integerGaussSum s n),
      ← mul_assoc (integerGaussSum s n),a,b]
    ring
  obtain ⟨x,hx,ex⟩ := X.dimRoot_real_pos
  obtain ⟨y,hy,ey⟩ := Y.dimRoot_real_pos
  obtain ⟨u,hu,eu⟩ := (X.conjugate σ).dimRoot_real_pos
  obtain ⟨v,hv,ev⟩ := (Y.conjugate σ).dimRoot_real_pos
  apply phase_cancel _ _ (u*v*y^2) (v*v*x^2) (by positivity) (by positivity)
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,ex,ey,eu,ev] using eq

end CatLib.Witt
