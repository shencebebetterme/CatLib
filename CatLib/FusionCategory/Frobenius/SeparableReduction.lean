/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:20:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparableEquation

/-! # Recognizing separability after specialization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {F L R : Type} [Field F] [Field L] [Algebra F L] [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra.IsAlgebraic F L]

theorem power_separable (p n : ℕ) [Fact p.Prime] [CharP F p] {b x : L} (z : R →+* F) (P : R[X])
    (base : b ∈ (algebraMap F L).range) (nz : b ≠ 0)
    (e : eval₂ ((algebraMap F L).comp z) (x^(p^(n+1))) P = b * x) :
    IsSeparable F x := by
  let S := separableClosure F L
  have : CharP S p := charP_of_injective_algebraMap (algebraMap F _).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F _).injective p
  have pow (k : ℕ) : x^(p^k) ∈ S → x ∈ S := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      apply ih
      let φ := iterateFrobenius L p k
      have eq := congrArg φ e
      rw [hom_eval₂,map_mul] at eq
      have r : φ (x^(p^(n+1))) ∈ S := by
        rw [show φ (x^(p^(n+1))) = (x^(p^(n+1)))^(p^k) from rfl,← pow_mul,← pow_add,
          show n+1+k = k+1+n by omega,pow_add,pow_mul]
        exact pow_mem m _
      have v : φ b ∈ S := by
        obtain ⟨a,ha⟩ := base
        rw [← ha,iterateFrobenius_def]
        exact pow_mem (S.algebraMap_mem a) _
      have y : φ b * φ x ∈ S := by
        rw [← eq]
        clear e eq
        induction P using Polynomial.induction_on' with
        | add P Q hv hu => rw [eval₂_add]; exact add_mem hv hu
        | monomial i a =>
          rw [eval₂_monomial,RingHom.comp_apply,RingHom.comp_apply,iterateFrobenius_def]
          exact mul_mem (pow_mem (S.algebraMap_mem _) _) (pow_mem r _)
      have q := S.div_mem y v
      rwa [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ φ.injective).mpr nz)] at q
  obtain ⟨k,a,ha⟩ := IsPurelyInseparable.pow_mem S p x
  exact mem_separableClosure_iff.mp (pow k (ha ▸ a.property))

end CatLib.Frobenius.External.Companion.Affine.Jets
