/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:49:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralIntertwiner
import CatLib.HopfAlgebra.Quantum.LowestString

/-! # Integral Cartan characters under both dualities

On the commutative toral part the antipode agrees with the Chevalley
involution. Thus a shifted binomial of order `t` acts on the dual
by the transpose of the binomial at shift `t−1−c`, with sign `(-1)^t`.
The normalization at the negative weight becomes the vanishing
Gaussian coefficient with upper index one less than the lower index.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module CategoryTheory HopfAlgebra
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι)

private theorem factor_binomial_commute (i : ι) (a c : ℤ) (t : ℕ) :
    Commute (cartanFactor (generic D) i a) (genericBinomial D i c t) := by
  induction t with
  | zero => rw [genericBinomial_zero]; exact Commute.one_right _
  | succ t ih =>
    rw [genericBinomial]
    exact ((cartanFactor_commute _ _ _ _).mul_right ih).smul_right _

private theorem antipode_chevalley (i : ι) (c : ℤ) (t : ℕ) :
    antipode Frac (genericBinomial D i c t) =
      chevalley (generic D) (genericBinomial D i c t) := by
  have e (a : ℤ) : antipode Frac (cartanFactor (generic D) i a) =
      chevalley (generic D) (cartanFactor (generic D) i a) := by
    simp only [cartanFactor, map_smul, map_sub, K, Kinv, antipode_gen, chevalley_gen]
    rfl
  induction t with
  | zero => simp
  | succ t ih =>
    rw [genericBinomial, map_smul, map_smul, antipode_mul_antidistrib, ih, e,
      ← map_mul, (factor_binomial_commute D i (c-t) c t).eq]

variable [CharZero k]

/-- The antipode inverts the torus, shifting the upper index of the binomial. -/
theorem antipode_toralBinomial (i : ι) (c : ℤ) (t : ℕ) :
    antipode k (toralBinomial D i c t) =
      (-1 : k)^t • toralBinomial D i (t-c-1) t := by
  have e : integralAntipode D (integralBinomial D i c t) =
      (-1)^t * integralBinomial D i (t-c-1) t := by
    apply Subtype.ext
    exact (antipode_chevalley D i c t).trans (chevalley_genericBinomial D i c t)
  unfold toralBinomial
  refine (specializedAntipode_apply D _).trans ?_
  have hneg : specialize D (-1) = -1 := by rw [map_neg (specialize D) 1, map_one]
  rw [e, map_mul, map_pow, hneg, Algebra.smul_def, map_pow, map_neg _ (1 : k), map_one]

/-- On the toral part the inverse antipode has the same formula. -/
theorem inverseAntipode_toralBinomial (i : ι) (c : ℤ) (t : ℕ) :
    (hasBijectiveAntipode D).inverse (toralBinomial D i c t) =
      (-1 : k)^t • toralBinomial D i (t-c-1) t := by
  apply (hasBijectiveAntipode D).1
  rw [HasBijectiveAntipode.antipode_inverse, map_smul, antipode_toralBinomial,
    show (t : ℤ)-(t-c-1)-1 = c by omega, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_smul]

/-- The counit has integral weight zero. -/
theorem counit_toralBinomial (i : ι) (t : ℕ) :
    specializedAugmentation D (toralBinomial D i 0 t) = quantumChoose (D.param i) 0 t := by
  have e := (unit_boundedHighest D).binomial D 0 i (by simp) t
  change specializedAugmentation D (toralBinomial D i 0 t) * 1 =
    quantumChoose (D.param i) 0 t * 1 at e
  simpa only [mul_one] using e

namespace WeightModule
variable {D} {X : WeightModule D}

omit [CharZero k] in
/-- It suffices to check the normalized binomials on a homogeneous basis. -/
theorem HasIntegralWeights.of_basis
    (h : ∀ j i t, X.obj.ρ (toralBinomial D i (-X.p.degree j i) (t+1)) (X.p.basis j) = 0) :
    X.HasIntegralWeights := by
  intro a x hx
  refine ⟨hx, fun i t => ?_⟩
  have e : X.obj.ρ (toralBinomial D i (-a i) (t+1)) * X.p.proj a = 0 := by
    apply X.p.basis.ext
    intro j
    rw [Module.End.mul_apply, WeightBasis.proj_basis, LinearMap.zero_apply]
    split
    next he => subst a; exact h j i t
    · rw [map_zero]
  have g := LinearMap.congr_fun e x
  rwa [Module.End.mul_apply, hx, LinearMap.zero_apply] at g

theorem HasIntegralWeights.unit (D : Datum k ι) :
    (WeightModule.unit D).HasIntegralWeights := by
  apply of_basis
  intro j i t
  change specializedAugmentation D (toralBinomial D i (-0) (t+1)) * _ = 0
  rw [neg_zero, counit_toralBinomial, quantumChoose_eq_zero _ (Nat.succ_pos _), zero_mul]

omit [CharZero k] in
/-- A toral binomial acts by a scalar even at negative shifted coordinates. -/
theorem IntegralWeight.binomial_scalar {a : ι → ℤ} {x : X.obj.V}
    (hx : X.IntegralWeight a x) (i : ι) (c : ℤ) (t : ℕ) :
    ∃ z : k, X.obj.ρ (toralBinomial D i c t) x = z • x := by
  induction t generalizing c with
  | zero => exact ⟨1,by simp⟩
  | succ t ih =>
    suffices h : ∀ (m : ℕ) (d : ℤ), 0 ≤ a i + d + m →
        ∃ z : k, X.obj.ρ (toralBinomial D i d (t+1)) x = z • x from
      h (-(a i+c)).toNat c (by omega)
    intro m
    induction m with
    | zero =>
      intro d hd
      exact ⟨_,hx.binomial i d (a i+d).toNat _ (by omega)⟩
    | succ m hm =>
      intro d hd
      obtain ⟨z,hz⟩ := hm (d+1) (by omega)
      obtain ⟨w,hw⟩ := ih d
      rw [toralBinomial_step, map_add, LinearMap.add_apply, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, map_mul, Module.End.mul_apply, hw,
        map_smul, (X.hasWeight_of_proj hx.proj).inv D, smul_smul, smul_smul,
        ← eq_sub_iff_add_eq, ← sub_smul] at hz
      exact ⟨_, ((inv_smul_eq_iff₀ (show weight (D.param i) (t+1) ≠ 0 from
        Units.ne_zero _)).mpr hz.symm).symm.trans (smul_smul _ _ _)⟩

namespace HasIntegralWeights

omit [CharZero k] in
private theorem dual_basis (hx : X.HasIntegralWeights) (j : X.Index) (i : ι) (t : ℕ) :
    letI := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
    (X.obj.ρ ((-1 : k)^(t+1) •
      toralBinomial D i ((t : ℤ) - X.p.degree j i) (t+1))).dualMap
        (X.p.basis.dualBasis j) = 0 := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  apply X.p.basis.ext
  intro l
  rw [LinearMap.dualMap_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.zero_apply]
  by_cases e : l = j
  · subst l
    rw [(hx.basis j).binomial i _ t (t+1) (by omega), quantumChoose_eq_zero _ (Nat.lt_succ_self t),
      zero_smul, map_zero, smul_zero]
  obtain ⟨z,hz⟩ := (hx.basis l).binomial_scalar i
    ((t : ℤ) - X.p.degree j i) (t+1)
  rw [hz, map_smul, Basis.dualBasis_apply_self, ite_eq_right e, smul_zero, smul_zero]

theorem dual (hx : X.HasIntegralWeights) : X.dual.HasIntegralWeights := by
  apply of_basis
  intro j i t
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  change (X.obj.ρ (antipode k (toralBinomial D i (-(-X.p.degree j i)) (t+1)))).dualMap
    (X.p.basis.dualBasis j) = 0
  rw [neg_neg, antipode_toralBinomial,
    show ((t+1 : ℕ) : ℤ) - X.p.degree j i - 1 = t - X.p.degree j i by omega]
  exact hx.dual_basis j i t

theorem inverseDual (hx : X.HasIntegralWeights) : X.inverseDual.HasIntegralWeights := by
  apply of_basis
  intro j i t
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  change (X.obj.ρ ((hasBijectiveAntipode D).inverse
    (toralBinomial D i (-(-X.p.degree j i)) (t+1)))).dualMap (X.p.basis.dualBasis j) = 0
  rw [neg_neg, inverseAntipode_toralBinomial,
    show ((t+1 : ℕ) : ℤ) - X.p.degree j i - 1 = t - X.p.degree j i by omega]
  exact hx.dual_basis j i t

end HasIntegralWeights
end WeightModule
end CatLib.QuantumGroup.Lusztig
