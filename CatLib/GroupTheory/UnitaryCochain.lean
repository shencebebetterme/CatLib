/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:01:01 +08:00
-/
module

public import CatLib.GroupTheory.TwistedEtaleDatum
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! # Unitary gauges for finite twisted group algebras

If |ω| = 1 then log|γ| is a real 2-cocycle. Averaging over the last
variable yields a primitive, so rescaling each homogeneous line by a
positive real number makes |γ| = 1. The product law then forces |R| = 1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

/-- The logarithm of the modulus takes products in ℂˣ to sums in ℝ. -/
def logModulus (u : ℂˣ) := Real.log ‖(u : ℂ)‖

theorem logModulus_mul (u v : ℂˣ) : logModulus (u*v) = logModulus u + logModulus v := by
  rw [logModulus,Units.val_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr u.ne_zero)
    (norm_ne_zero_iff.mpr v.ne_zero)]
  rfl

theorem logModulus_zero_iff (u : ℂˣ) : logModulus u = 0 ↔ ‖(u : ℂ)‖ = 1 := by
  rw [logModulus,Real.log_eq_zero,or_iff_right (norm_ne_zero_iff.mpr u.ne_zero),
    or_iff_left (ne_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (norm_nonneg _)))]

/-- Exponentiation as a positive unit in ℂ, with log|exp(t)| = t. -/
def positiveUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')

theorem logModulus_positiveUnit (t : ℝ) : logModulus (positiveUnit t) = t := by
  simp [logModulus,positiveUnit]

variable {G : Type*} [Group G] {ω : G → G → G → ℂˣ}

/-- The associator has values in U(1) ⊂ ℂˣ. -/
def IsUnitaryAssociator (ω : G → G → G → ℂˣ) : Prop :=
  ∀ a b c, ‖(ω a b c : ℂ)‖ = 1

namespace IsSubgroupAlgebraCochain
variable {F : Subgroup G} {γ : F → F → ℂˣ} (law : IsSubgroupAlgebraCochain ω F γ)
    (unitary : IsUnitaryAssociator ω)

include law unitary in
theorem log_cocycle (a b c : F) :
    logModulus (γ a b) + logModulus (γ (a*b) c) =
      logModulus (γ b c) + logModulus (γ a (b*c)) := by
  have eq := congrArg logModulus (law a b c)
  rw [logModulus_mul,logModulus_mul,logModulus_mul,
    (logModulus_zero_iff _).mpr (unitary _ _ _),zero_add] at eq
  exact eq

variable [Fintype F]

/-- The row mean m(a) = |F|⁻¹ ∑_b log|γ(a,b)|. -/
def rowMean (γ : F → F → ℂˣ) (a : F) : ℝ :=
  (∑ b, logModulus (γ a b)) / Fintype.card F

include law unitary in
/-- For finite F the row mean satisfies log|γ(a,b)| = m(a)+m(b)−m(ab). -/
theorem rowMean_coboundary (a b : F) :
    logModulus (γ a b) + rowMean γ (a*b) = rowMean γ a + rowMean γ b := by
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset F) = Finset.univ)
    (fun c _ => law.log_cocycle unitary a b c)
  have perm := Equiv.sum_comp (Equiv.mulLeft b) (fun c => logModulus (γ a c))
  simp only [Equiv.coe_mulLeft] at perm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,perm,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at eq
  unfold rowMean
  have nz : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  linear_combination eq

include law unitary in
/-- The positive rescaling s(a)=exp m(a) makes γ(a,b)s(ab)/(s(a)s(b)) unitary. -/
theorem rescale_unitary (a b : F) :
    let s := fun x => positiveUnit (rowMean γ x)
    ‖((γ a b * s (a*b) / (s a * s b) : ℂˣ) : ℂ)‖ = 1 := by
  intro s
  apply (logModulus_zero_iff _).mp
  apply add_right_cancel (b := logModulus (s a * s b))
  rw [zero_add,← logModulus_mul,div_mul_cancel,logModulus_mul,logModulus_mul]
  simp only [s,logModulus_positiveUnit]
  exact law.rowMean_coboundary unitary a b

end IsSubgroupAlgebraCochain

namespace TwistedEtaleDatum
variable (P : TwistedEtaleDatum ω)

/-- The parameters γ and ε have values in U(1). -/
def IsUnitary : Prop :=
  (∀ a b, ‖(P.γ a b : ℂ)‖ = 1) ∧ ∀ x a, ‖(P.ε x a : ℂ)‖ = 1

/-- For fixed x, log|R(x,−)| is additive when |γ| = |ω| = 1. A finite
group admits no nonzero homomorphism to (ℝ,+). -/
theorem isUnitary_of_gamma [Finite G] (unitary : IsUnitaryAssociator ω)
    (hγ : ∀ a b, ‖(P.γ a b : ℂ)‖ = 1) : P.IsUnitary := by
  let := Fintype.ofFinite P.F
  refine ⟨hγ,fun x a => ?_⟩
  let r (b : P.F) := logModulus (P.R x b)
  have add (b c : P.F) : r (b*c) = r b + r c := by
    let u : P.F := ⟨x.val⁻¹*b.val*x.val,by
      simpa using P.normal x⁻¹ b⟩
    let v : P.F := ⟨x.val⁻¹*c.val*x.val,by
      simpa using P.normal x⁻¹ c⟩
    have prod := P.product x b c u v (by simp [u,← mul_assoc]) (by simp [v,← mul_assoc])
    have conj : logModulus (conjugationCochain ω x b c) = 0 := by
      apply (logModulus_zero_iff _).mpr
      rw [conjugationCochain,Units.val_div_eq_div_val,Units.val_mul,norm_div,norm_mul,
        unitary,unitary,unitary,one_mul,div_one]
    have e := congrArg logModulus prod
    simp only [logModulus_mul,conj,(logModulus_zero_iff _).mpr (hγ b c),
      (logModulus_zero_iff _).mpr (hγ u v),zero_add,add_zero] at e
    exact e
  have zero (b : P.F) : r b = 0 := by
    have e := Equiv.sum_comp (Equiv.mulLeft b) r
    simp only [Equiv.coe_mulLeft,add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,add_eq_right] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have norm := (logModulus_zero_iff _).mp (zero ⟨_,P.normal x a⟩)
  simp [ε,Units.val_inv_eq_inv_val,norm]

/-- The U(1)-valued multiplication cochain. -/
def IsUnitary.gammaCircle {P : TwistedEtaleDatum ω} (u : P.IsUnitary) (a b : P.F) : Circle :=
  ⟨P.γ a b,mem_sphere_zero_iff_norm.mpr (u.1 a b)⟩

/-- The U(1)-valued equivariant action ε_x(f). -/
def IsUnitary.epsilonCircle {P : TwistedEtaleDatum ω} (u : P.IsUnitary)
    (x : P.H) (a : P.F) : Circle :=
  ⟨P.ε x a,mem_sphere_zero_iff_norm.mpr (u.2 x a)⟩

end TwistedEtaleDatum
end CatLib
