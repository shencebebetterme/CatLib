/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/FrobeniusSchur/EuclidDescent.lean.
-/
module

public import CatLib.FusionCategory.Indicators.AnnularIndicatorReciprocity
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.NumberTheory.IndicatorCyclotomicField
public import CatLib.NumberTheory.CyclotomicPowers

/-! # Generalized indicators at the twist level

The annular identity is only needed for the smaller of the two indices.
Divide the winding by the positive degree and use reciprocity on the
remainder. This puts the trace in the twist field even for imprimitive
pairs and does not use a congruence kernel.
-/

public section
namespace CatLib

namespace FusionCenter

open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

/-- If `ν (l + m) = θ⁻¹ * ν l` for all integers `l`, then `ν (l + q * m) = θ ^ (-q) * ν l` for
all integers `l` and `q`. -/
private theorem descent_add_mul {k : Type*} [Field k] {θ : k} (hθ : θ ≠ 0) {w : ℤ → k} {m : ℤ}
    (hT : ∀ l : ℤ, w (l + m) = θ⁻¹ * w l) (l q : ℤ) :
    w (l + q * m) = θ ^ (-q) * w l := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, ← add_assoc, hT, ih, neg_add, zpow_add₀ hθ, zpow_neg_one]
    ring
  | pred q ih =>
    have h := hT (l + (-(q : ℤ) - 1) * m)
    have e : l + (-(q : ℤ) - 1) * m + m = l + -(q : ℤ) * m := by ring
    rw [e, ih, neg_neg] at h
    have h' : w (l + (-(q : ℤ) - 1) * m) = θ * (θ ^ (q : ℤ) * w l) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
    have e2 : -(-(q : ℤ) - 1) = (q : ℤ) + 1 := by ring
    rw [h', e2, zpow_add₀ hθ, zpow_one]
    ring

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist) {N : ℕ} [NeZero N]
  (period : ∀ i,twistScalar ℂ r i ^ N=1)
local notation "L" => SimpleClass (Center C)

local notation "ν" => generalizedIndicator p r ht

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- Any integer number of full turns acts by inverse twist powers. -/
theorem generalizedIndicator_add_zturns (i : L) (V : C) (m : ℕ) (l q : ℤ) :
    ν i V m (l + q * ((m+1:ℕ):ℤ)) = twistScalar ℂ r i ^ (-q) * ν i V m l :=
  descent_add_mul (centerTwistScalar_ne_zero r i) (w := ν i V m)
    (fun a => by rw [add_comm, generalizedIndicator_add_degree]) l q

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- A nonnegative number of full turns multiplies the trace by an ordinary power. -/
theorem generalizedIndicator_add_turns (i : L) (V : C) (m : ℕ) (l : ℤ) (q : ℕ) :
    ν i V m (l + q * ((m+1:ℕ):ℤ)) = (twistScalar ℂ r i)⁻¹ ^ q * ν i V m l := by
  rw [generalizedIndicator_add_zturns, zpow_neg, zpow_natCast, inv_pow]

include hs period

/-- All integer windings at positive degree lie in the field of the twists. -/
theorem generalizedIndicator_mem_twistField (i : L) (V : C) (m : ℕ) (l : ℤ) :
    ν i V m l ∈ indicatorValueField ℂ N := by
  let := FusionCategory.ofExisting ℂ C
  let F := indicatorValueField ℂ N
  have entries (x y : L) : centerNormalizedS p r x y ∈ F := by
    let ζ := Complex.exp (2*Real.pi*Complex.I/N)
    have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
    rw [show F = ℚ⟮ζ⟯ from indicatorValueField_eq_adjoin_root hζ]
    exact normalized_sMatrix_mem_twistLevelField p hs r ht period hζ x y
  induction m using Nat.strong_induction_on generalizing i l with
  | _ m ih =>
    have key (a : ℕ) (ha : a < m+1) : ν i V m a ∈ F := by
      cases a with
      | zero =>
        simp only [Nat.cast_zero, generalizedIndicator, zpow_zero, Units.val_one, LinearMap.trace_one]
        exact F.natCast_mem _
      | succ a =>
        have e := annular_indicator_reciprocity_of_le p hs r ht V a m (by omega)
          (fusionDualClass ℂ i)
        rw [fusionDualClass_involutive] at e
        rw [← e]
        exact F.sum_mem fun j _ => F.mul_mem (entries _ _) (ih a (by omega) j _)
    let d := ((m+1:ℕ) : ℤ)
    have hd : 0 < d := by positivity
    have eq : l = ((l % d).toNat : ℤ) + (l / d) * d := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg l hd.ne'), mul_comm, Int.emod_add_mul_ediv]
    rw [eq, generalizedIndicator_add_zturns]
    have t : twistScalar ℂ r i ∈ F := subset_adjoin ℚ _ (period i)
    exact F.mul_mem (F.pow_mem t _) (key _ (by have := Int.emod_lt_of_pos l hd; unfold d at *; omega))

/-- The Galois action on every winding is computed by multiplying that winding.
The residue must also be coprime to the degree. -/
theorem generalizedIndicator_galois (i : L) (V : C) (m : ℕ) (l a : ℤ)
    (cop : IsCoprime ((m+1:ℕ):ℤ) a) (unit : IsCoprime (N:ℤ) a)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ N) (σ : ℂ ≃ₐ[ℚ] ℂ) (power : σ ζ = ζ ^ a) :
    σ (ν i V m l) = ν i V m (l * a) := by
  let M := (m+1)*N
  let : NeZero M := ⟨(Nat.mul_pos (Nat.succ_pos m) (NeZero.pos N)).ne'⟩
  have dv : N ∣ M := dvd_mul_left _ _
  obtain ⟨k,nc,parity⟩ := coprime_residue_nat (M := M) (a := a)
    (by simpa only [M, Nat.cast_mul] using cop.mul_left unit)
  have same : σ ζ = ζ ^ k := by
    rw [power, ← zpow_natCast]
    exact zpow_eq_of_period (root.ne_zero (NeZero.ne N)) root.pow_eq_one
      (parity.symm.of_dvd (by exact_mod_cast dv))
  have mem : ν i V m l ∈ ℚ⟮ζ⟯ := by
    rw [← indicatorValueField_eq_adjoin_root root]
    exact generalizedIndicator_mem_twistField p hs r ht period i V m l
  rw [generalizedIndicator_galois_mul p r ht i V m l (period i) nc root σ same mem]
  unfold generalizedIndicator
  have order := orderOf_dvd_of_pow_eq_one (generalizedRotationUnit_pow_period p r ht i V m (period i))
  rw [zpow_eq_zpow_iff_modEq.mpr ((parity.mul_left l).of_dvd (by exact_mod_cast order))]

end FusionCenter
end CatLib
