/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:59:39 +08:00
-/
module

public import CatLib.Modular.WZW.Charge
public import CatLib.Modular.WZW.Twist

/-! # The WZW Gaussian on the level quotient

The basic form is integral and even on the coroot lattice. Consequently
the exponential of half the quadratic form descends to the finite
quotient `P / κ Q∨`. Its polarization is the level pairing, and the
quotient by its vacuum value on the shifted alcove is the conformal twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open AlternatingFourier
open scoped Pointwise

namespace Weight
variable {t : DynkinType} {k : ℕ}

theorem shifted_eq (a : Weight t k) : a.shifted = a.vector + t.weylVector := by
  apply t.dynkinCoordinates.injective
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [coordinates_shifted, DynkinType.dynkinCoordinates_apply, Submodule.coe_add,
    LinearMap.map_add₂, a.vector_pairing, t.weylVector_pairing, Int.cast_add,
    Int.cast_natCast, Int.cast_one]

@[simp] theorem shifted_vacuum (t : DynkinType) (k : ℕ) :
    (vacuum t k).shifted = t.weylVector := by
  apply t.dynkinCoordinates.injective
  funext i
  rw [coordinates_shifted]
  simp [vacuum, DynkinType.weylVector]

theorem shifted_norm (a : Weight t k) :
    t.levelForm.form a.shifted a.shifted =
      a.casimir + t.levelForm.form t.weylVector t.weylVector := by
  rw [shifted_eq, Submodule.coe_add, casimir]
  simp only [map_add, LinearMap.add_apply, map_smul, smul_eq_mul]
  rw [t.levelForm.symmetric.eq (t.weylVector : Fin t.rank → ℝ) a.vector]
  ring

end Weight

namespace DynkinType
variable (t : DynkinType)

/-- The coroot lattice is even for the basic form. -/
theorem coroot_even (x : Fin t.rank → ℝ) (hx : x ∈ (t.rootPairing ℝ).corootSpan ℤ) :
    ∃ n : ℤ, t.levelForm.form x x = 2 * n := by
  rw [LevelForm.corootSpan_eq (t.base ℝ)] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨j,rfl⟩ := (t.simpleIndex ℝ).surjective i
    refine ⟨t.corootScale j, ?_⟩
    rw [RootPairing.Base.toCoweightBasis_apply, t.simple_coroot, t.levelForm_entry,
      t.cartan_diag, Int.cast_ofNat, Int.cast_natCast, mul_comm]
  | zero => exact ⟨0, by simp⟩
  | add y z hy hz h g =>
    obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := g
    rw [← LevelForm.corootSpan_eq (t.base ℝ)] at hy hz
    obtain ⟨l,hl⟩ := Submodule.mem_one.mp (t.levelForm.integral hy z hz)
    change (l : ℝ) = t.levelForm.form y z at hl
    refine ⟨m + n + l, ?_⟩
    rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, t.levelForm.symmetric.eq z y,
      hm, hn, ← hl, Int.cast_add, Int.cast_add]
    ring
  | smul r y _ h =>
    obtain ⟨n,hn⟩ := h
    refine ⟨r * r * n, ?_⟩
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul, hn]
    push_cast
    ring

variable (k : ℕ)

theorem gaussian_period (x y : t.levelForm.lattice)
    (h : (Submodule.Quotient.mk x : t.LevelGroup k) = Submodule.Quotient.mk y) :
    Complex.exp ((t.levelForm.form x x / t.shiftedLevel k : ℝ) * ((Real.pi : ℂ) * Complex.I)) =
    Complex.exp ((t.levelForm.form y y / t.shiftedLevel k : ℝ) * ((Real.pi : ℂ) * Complex.I)) := by
  let z := (t.shiftedLevel k : ℝ)⁻¹ • ((x : Fin t.rank → ℝ) - y)
  have hz : z ∈ (t.rootPairing ℝ).corootSpan ℤ :=
    (t.levelForm.period (t.base ℝ) _ x y).mp h
  obtain ⟨m, hm⟩ := t.coroot_even z hz
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (y.property z hz)
  change (n : ℝ) = t.levelForm.form y z at hn
  have hk : (t.shiftedLevel k : ℝ) ≠ 0 := by exact_mod_cast (t.shiftedLevel_pos k).ne'
  have hx : (x : Fin t.rank → ℝ) = (t.shiftedLevel k : ℝ) • z + y := by
    unfold z
    rw [smul_inv_smul₀ hk, sub_add_cancel]
  have diff : t.levelForm.form x x / t.shiftedLevel k =
      t.levelForm.form y y / t.shiftedLevel k + 2 * ((t.shiftedLevel k : ℝ) * m + n) := by
    rw [hx]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [t.levelForm.symmetric.eq z y, hm, ← hn]
    field_simp
    ring
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨t.shiftedLevel k * m + n, ?_⟩
  rw [diff]
  push_cast
  ring

/-- Exponential of the basic quadratic form on `P / κ Q∨`. -/
def gaussian : t.LevelGroup k → ℂ :=
  Quotient.lift (fun x : t.levelForm.lattice =>
    Complex.exp ((t.levelForm.form x x / t.shiftedLevel k : ℝ) * ((Real.pi : ℂ) * Complex.I)))
    (fun x y h => t.gaussian_period k x y (Quotient.sound h))

theorem gaussian_mk (x : t.levelForm.lattice) :
    t.gaussian k (Submodule.Quotient.mk x) =
      Complex.exp ((t.levelForm.form x x / t.shiftedLevel k : ℝ) * ((Real.pi : ℂ) * Complex.I)) :=
  rfl

@[simp] theorem gaussian_zero : t.gaussian k 0 = 1 := by
  change t.gaussian k (Submodule.Quotient.mk (0 : t.levelForm.lattice)) = 1
  rw [gaussian_mk]
  simp

@[simp] theorem norm_gaussian (x : t.LevelGroup k) : ‖t.gaussian k x‖ = 1 := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [gaussian_mk, ← mul_assoc, ← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _

theorem gaussian_ne_zero (x : t.LevelGroup k) : t.gaussian k x ≠ 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact Complex.exp_ne_zero _

@[simp] theorem gaussian_neg (x : t.LevelGroup k) : t.gaussian k (-x) = t.gaussian k x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change t.gaussian k (Submodule.Quotient.mk (-x)) = _
    rw [gaussian_mk, gaussian_mk, Submodule.coe_neg, map_neg, LinearMap.map_neg₂, neg_neg]

/-- The level bicharacter is the polarization of the Gaussian. -/
theorem gaussian_add (x y : t.LevelGroup k) :
    t.gaussian k (x + y) = t.gaussian k x * t.gaussian k y *
      levelBicharacter t.levelForm.form t.levelForm.symmetric t.levelForm.lattice
        (t.shiftedLevel k) x y := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
      change t.gaussian k (Submodule.Quotient.mk (x + y)) = _ * _ * Complex.exp
        ((t.levelForm.form x y / t.shiftedLevel k : ℝ) * (2 * (Real.pi : ℂ) * Complex.I))
      rw [gaussian_mk, gaussian_mk, gaussian_mk, ← Complex.exp_add, ← Complex.exp_add,
        Submodule.coe_add, map_add, LinearMap.map_add₂, LinearMap.map_add₂,
        t.levelForm.symmetric.eq (y : Fin t.rank → ℝ) x]
      congr 1
      push_cast
      ring

/-- Vacuum normalization gives precisely the WZW twist. -/
theorem gaussian_shifted (a : Weight t k) :
    t.gaussian k (Submodule.Quotient.mk a.shifted) =
      a.twist * t.gaussian k (Submodule.Quotient.mk (Weight.vacuum t k).shifted) := by
  rw [gaussian_mk, gaussian_mk, Weight.shifted_vacuum, a.shifted_norm, Weight.twist,
    ← Complex.exp_add, shiftedLevel]
  congr 1
  push_cast
  ring

/-- The Gaussian is invariant under the action on the level quotient. -/
theorem gaussian_weyl :
    letI := t.levelForm.quotientAction (t.shiftedLevel k)
    ∀ (w : t.WeylGroup) (x : t.LevelGroup k), t.gaussian k (w • x) = t.gaussian k x := by
  let := t.levelForm.quotientAction (t.shiftedLevel k)
  intro w x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change t.gaussian k (Submodule.Quotient.mk ⟨w.val x, t.levelForm.stable w x⟩) =
      t.gaussian k (Submodule.Quotient.mk x)
    rw [gaussian_mk, gaussian_mk]
    simp only [t.levelForm.invariant]

/-- Dual WZW weights have the same conformal twist. -/
@[simp] theorem twist_charge (a : Weight t k) : (t.charge k a).twist = a.twist := by
  have eq := t.levelForm.invariant t.longest (t.charge k a).shifted (t.charge k a).shifted
  rw [t.charge_shifted, map_neg, LinearMap.map_neg₂, neg_neg, a.shifted_norm,
    Weight.shifted_norm] at eq
  rw [Weight.twist, Weight.twist, add_right_cancel eq]

end DynkinType
end CatLib.WZW
