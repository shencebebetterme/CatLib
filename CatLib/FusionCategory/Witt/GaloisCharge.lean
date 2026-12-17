/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:17:01 +08:00
-/
module

public import CatLib.FusionCategory.Witt.DimensionSignature
public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.Modular.MugerCriterion

/-! # Galois conjugation of mixed Gauss sums and pivotal charges

Twisting the scalar action leaves the underlying pivot unchanged. The resulting
Gauss sum is conjugated term by term. A Witt-equivalent category with integral
positive dimension root controls the normalization of the charge.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (σ : ℂ ≃+* ℂ) (X : Model ℂ)

/-- The scalar of a fixed twist changes by `σ` after conjugating the scalar action. -/
theorem balancedTwistScalar_conjugate (t : BraidingTwist X.C) (i : SimpleClass X.C) :
    balancedTwistScalar (C := (X.conjugate σ).C) ℂ t i =
      σ (balancedTwistScalar (C := X.C) ℂ t i) := by
  have h := balancedTwistScalar_smul_id (C := (X.conjugate σ).C) ℂ t i
  change σ.symm (balancedTwistScalar (C := (X.conjugate σ).C) ℂ t i) •
    𝟙 i.rep = t.θ.hom.app i.rep at h
  exact σ.symm_apply_eq.mp
    (smul_left_injective ℂ (id_nonzero i.rep) (h.trans (balancedTwistScalar_smul_id ℂ t i).symm))

/-- The mixed pivotal Gauss sum is conjugated term by term. -/
theorem pivotalGaussSum_conjugate (p : PivotalStructure X.C) :
    pivotalGaussSum (C := (X.conjugate σ).C) p = σ (pivotalGaussSum (C := X.C) p) := by
  unfold pivotalGaussSum
  rw [map_sum]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [map_mul]
  refine congrArg₂ (· * ·) ?_ (balancedTwistScalar_conjugate σ X _ i)
  unfold squaredNormOfIso
  rw [map_mul]
  exact congrArg₂ (· * ·) (conjugate_unit_scalar (C := X.C) σ _)
    (conjugate_unit_scalar (C := X.C) σ _)

/-- Conjugation commutes with normalization whenever `σ` preserves the
positive square root of the categorical dimension. -/
theorem pivotalCentralCharge_conjugate (p : PivotalStructure X.C)
    (h : (X.conjugate σ).dimRoot = σ X.dimRoot) :
    pivotalCentralCharge (C := (X.conjugate σ).C) p = σ (pivotalCentralCharge (C := X.C) p) := by
  let s := fun i : SimpleClass X.C => p.iso.app i.rep
  unfold pivotalCentralCharge
  rw [pivotalGaussSum_conjugate, map_div₀, ← (X.conjugate σ).dimRoot_eq s, ← X.dimRoot_eq s, h]

variable {X} {Y : Model ℂ}

/-- Conjugating a category Witt-equivalent to a positive ribbon model of
dimension `n²` gives charge `σ(ξ(Y))` on the conjugated positive pivot of `X`.
The new pivot need not be positive. -/
theorem pivotalCentralCharge_conjugate_of_class_eq
    [Fintype (SimpleClass Y.C)] (h : classOf X = classOf Y)
    {r : RibbonStructure X.C} {t : RibbonStructure Y.C} (hr : PositiveRibbon r)
    (ht : PositiveRibbon t) (n : ℕ)
    (dim : categoricalDimOfIso ℂ (fun i : SimpleClass Y.C => drinfeldIso i.rep) = (n : ℂ) ^ 2) :
    pivotalCentralCharge (C := (X.conjugate σ).C) r.toBraidingTwist.toPivotal =
      σ (multiplicativeCentralCharge t) := by
  let := SimpleClass.fintype ℂ X.C
  rw [pivotalCentralCharge_conjugate σ X _
    (dimRoot_conjugate_of_class_eq σ h (dimRoot_conjugate_of_nat_sq σ Y _ n dim)),
    pivotalCentralCharge_ribbon r (r.isModular_iff_isMugerNondegenerate.mpr X.nd),
    charge_eq_of_class_eq h hr ht]

end CatLib.Witt
