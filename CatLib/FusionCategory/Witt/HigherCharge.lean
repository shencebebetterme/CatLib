/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:35:00 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Signature.Higher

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

theorem Model.dimRoot_gauss : X.dimRoot = (‖ribbonGaussSum r‖ : ℂ) :=
  Signature.root_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)

/-- Clearing the conjugate dimension root leaves a factor depending only
on the first charge, the automorphism and the index. -/
theorem Model.integerGaussSum_normalized (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i, σ (twistScalar ℂ r i) ^ n = twistScalar ℂ r i)
    {γ : ℂ} (root : γ^3 = multiplicativeCentralCharge r) :
    integerGaussSum r n * σ X.dimRoot =
      σ (multiplicativeCentralCharge r) * (γ / σ (σ γ)) ^ n * X.dimRoot ^ 2 := by
  have hm := r.isModular_iff_isMugerNondegenerate.mpr X.nd
  obtain ⟨j, row, _⟩ := Signature.unique_vacuum r hm σ
  have a := Signature.integer_gauss_formula r hm σ n inv row
  have dim : Signature.intrinsic X.C = X.dimRoot ^ 2 := (Signature.positive X.C).sq.symm
  rw [Signature.vacuum_of_row r hm root σ row, dim] at a
  have nz := (map_ne_zero σ).mpr X.dimRoot_ne_zero
  rw [a,multiplicativeCentralCharge,← X.dimRoot_gauss r,map_div₀,map_pow]
  field_simp

/-- The positive root has a positive real representative. -/
theorem Model.dimRoot_real_pos (A : Model ℂ) : ∃ x : ℝ, 0 < x ∧ A.dimRoot = (x : ℂ) := by
  let s := fun i : SimpleClass A.C => drinfeldIso i.rep
  obtain ⟨x,hx,e⟩ := categoricalDimOfIso_positive_real s
  rw [A.dimRoot_eq s, e, Complex.ofReal_re]
  exact ⟨_,Real.sqrt_pos_of_pos hx,rfl⟩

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
  have eq := charge_eq_of_class_eq e hr hs
  have a := Signature.higher_integer_formula r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)
    root σ n (fun i => hσ _ ((ribbonTwistLevel_dvd_iff r _).mp (dvd_mul_right _ _) i))
  have b := Signature.higher_integer_formula s (s.isModular_iff_isMugerNondegenerate.mpr Y.nd)
    (root.trans eq) σ n (fun i => hσ _ ((ribbonTwistLevel_dvd_iff s _).mp (dvd_mul_left _ _) i))
  have h := congrArg (Signature.cat σ) e
  rw [Signature.cat_class, Signature.cat_class] at h
  have sign : Signature.sign σ (Signature.intrinsic X.C) =
      Signature.sign σ (Signature.intrinsic Y.C) := congrArg Additive.toMul h
  rw [a, b, sign, eq]

end CatLib.Witt
