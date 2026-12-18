/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:17:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairStage
public import CatLib.FusionCategory.Frobenius.OrbitFactors

/-! # The exceptional stage of dimension 156

The partial dimension 108 forces a factor of three in the stabilizer
product whenever the distinguished object has integer FP dimension.
This clears the remaining denominator in the squared quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Perron
local notation "T" => BasedRingData.upperCentralSeries (B)

local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)

private theorem three_dvd_factor (m h : ℕ) (e : m^2 = 108*h) : 3 ∣ h := by
  have prime : Nat.Prime 3 := by decide
  obtain ⟨a,rfl⟩ := prime.dvd_of_dvd_pow (show 3 ∣ m^2 by rw [e]; omega)
  have e' : a^2 = 12*h := by nlinarith
  obtain ⟨b,rfl⟩ := prime.dvd_of_dvd_pow (show 3 ∣ a^2 by rw [e']; omega)
  rw [mul_pow] at e'
  omega

theorem of_exceptional_stage (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (n : ℕ) (x : I) (int : ∃ m : ℕ, f x = m)
    (size : mass f (T n) = 156) (part : partialDimension (T n) x x = 108) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  let h := relativeMass (B) (hu) x n
  let k := orbitIndex (B) x n
  have pu := pseudoUnitary_of_weaklyIntegral weak
  have dim (S : Set I) : mass d S = ((mass f S : ℝ) : ℂ) := by
    have eq := mapped_mass S (RingEquiv.refl ℂ) 1 (fun i _ => by
      rw [RingEquiv.refl_apply,one_mul,← norm_eq C s,squaredNorm_eq_fpDim_sq pu]
      rfl)
    simpa only [RingEquiv.refl_apply,one_mul] using eq
  have w : weight C n x = (h : ℂ) * 156 := by
    rw [weight_relative,dim,size,Complex.ofReal_ofNat]
  have rel : mass f (piece C n x) = (h : ℝ)*156 := by
    apply Complex.ofReal_injective
    rw [← dim,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    exact w
  have prod := partial_mass (closed_stage (B) n) x
  change partialDimension (T n) x x * mass f (piece C n x) = _ at prod
  rw [part,rel,size] at prod
  have sqx : f x ^ 2 = 108*h := by linarith
  obtain ⟨m,hm⟩ := int
  have posx := pos x
  have hp : 0 < (h : ℝ) := by nlinarith
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < h by exact_mod_cast hp).ne'
  rw [hm] at sqx
  obtain ⟨b,hb⟩ := three_dvd_factor m h (by exact_mod_cast sqx)
  have div : (h : ℂ) = 3 * b := by exact_mod_cast hb
  have num : categoricalDimOfIso ℂ s = (k : ℂ) * (h * 156) := by rw [index_weight s x n,w]
  have den : squaredNormOfIso ℂ (s x) = (108 : ℂ) * h := by
    rw [squaredNorm_eq_fpDim_sq pu,← Complex.ofReal_pow,
      show fusionFPDim ℂ x.rep = m from hm,sqx,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_ofNat]
  have eq : categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x) =
      ((k^2 * 676 * b : ℕ) : ℂ) := by
    rw [num,den,div_eq_iff (mul_ne_zero (by norm_num) hn),div]
    push_cast
    ring
  rw [eq]
  exact isIntegral_natCast _

theorem integral_pair_stage_bound (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (int : ∃ m : ℕ, f x = m)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    190 ≤ mass f (T (n+1)) := by
  rcases pair_stage_gap s weak even ne pair fail with h | ⟨size,part,_⟩
  · exact h
  exact (fail (of_exceptional_stage s weak (n+1) x int size part)).elim

end Perron
end CatLib.Frobenius.Tower
