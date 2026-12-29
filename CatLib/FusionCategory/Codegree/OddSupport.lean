/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:55:30 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterMoments
public import CatLib.NumberTheory.PowerSumSeparation
public import CatLib.TensorCategory.TensorPower.Grothendieck

/-! # Vanishing at a prime-to-codegree character

A central object of even twist order gives multiplicity spaces whose
dimensions tend to zero 2-adically. Isolating one character converts that
statement into exact vanishing. We use only the ordinary integral
Grothendieck ring and complete complex character rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector GrothendieckRing
open scoped ComplexConjugate Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)

/-- Weighted moments compute the dimension of the Hom space from the
dual of the testing object into a tensor power. -/
theorem object_moment (e : I ≃ R) (Y X : C) (n : ℕ) :
    (∑ j, (e j (of Y) / dualCodegree (e j)) * e j (of X) ^ n) =
      (Module.finrank ℂ ((Yᘁ : C) ⟶ tensorPowerObject X n) : ℂ) := by
  rw [← full_object e e.injective rfl]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [of_tensorPowerObject,map_pow,character_dual_object,starRingEnd_self_apply,
    div_mul_eq_mul_div,mul_comm]

theorem vanishing_of_divisible_moments (e : I ≃ R) (Y : C)
    {p : ℕ} [Fact p.Prime] (v : ℕ)
    (h : ∀ (X : C) (n : ℕ), p^(n-v) ∣
      Module.finrank ℂ ((Yᘁ : C) ⟶ tensorPowerObject X (p^n)))
    (χ : R) {z : ℂ} {f : ℕ} (iz : IsIntegral ℤ z)
    (hf : dualCodegree χ * z = f) (cop : p.Coprime f) : χ (of Y) = 0 := by
  obtain ⟨k,rfl⟩ := e.surjective χ
  have nz : dualCodegree (e k) ≠ 0 :=
    fun h => (dualCodegree_positive (e k)).ne' (congrArg Complex.re h)
  have cd (j : I) : IsIntegral ℤ (dualCodegree (e j)) :=
    IsIntegral.sum _ fun i _ =>
      (grothendieck_character_isIntegral _ _).mul (grothendieck_character_isIntegral _ _)
  let a (i : I) := e k (of (i.repᘁ : C))
  have pair (j : I) : ∑ i : I, e j (of i.rep) * a i =
      if e j = e k then dualCodegree (e j) else 0 := by
    simpa only [a,character_dual_eq_conjugate] using cross_character (e j) (e k)
  apply (div_eq_zero_iff.mp (show e k (of Y) / dualCodegree (e k) = 0 from ?_)).resolve_right nz
  refine PowerSum.isolated_zero (fun X j => e j (of X))
    (fun j => e j (of Y) / dualCodegree (e j))
    (fun _ _ => grothendieck_character_isIntegral _ _) ?_ (𝟙_ C) ?_ ?_
    a (fun _ => grothendieck_character_isIntegral _ _) SimpleClass.rep k ?_ iz ?_ cop ?_
  · intro j
    rw [div_eq_mul_inv]
    exact (grothendieck_character_isIntegral (e j) (of Y)).isAlgebraic.mul (cd j).isAlgebraic.inv
  · intro j
    rw [of_unit,map_one]
  · intro X Z
    exact ⟨X ⊗ Z,fun j => by rw [of_tensor,map_mul]⟩
  · intro j hj
    rw [pair,ite_eq_right (e.injective.ne hj)]
  · rw [pair,ite_eq_left rfl,hf]
  · intro m
    refine ⟨m+v,fun X => ?_⟩
    rw [object_moment]
    have dv := h X (m+v)
    rw [Nat.add_sub_cancel] at dv
    obtain ⟨t,ht⟩ := dv
    rw [ht,Nat.cast_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero m
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
    exact isIntegral_natCast _

end CatLib.Codegree
