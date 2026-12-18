/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:15:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitDenominatorIdeal

/-! # Absorbing the square of the denominator ideal into the orbit indices -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
open scoped NumberField
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "h" => relativeMass (B) (hu)
local notation "k" => orbitIndex (B)
local notation "D" => categoricalDimOfIso ℂ

def allowance (n : ℕ) (x : I) := (k x n)^2 * h x n



theorem Clears.square {L : Ideal (𝓞 (K n))} (clear : Clears n x L) {r : 𝓞 (K n)} (hr : r ∈ L^2)
    (hy : y ∈ piece C n x) : IsIntegral ℤ (emb (K n) r * (d y / d x)^2) := by
  rw [sq] at hr
  refine Submodule.mul_induction_on (C := fun z =>
    IsIntegral ℤ (emb (K n) z * (d y / d x)^2)) hr ?_ ?_
  · intro a ha b hb
    rw [map_mul,sq,mul_mul_mul_comm]
    exact ((clear a).mp ha y hy).mul ((clear b).mp hb y hy)
  · intro a b ha hb
    rw [map_add,add_mul]
    exact ha.add hb

theorem Clears.multiplier {L : Ideal (𝓞 (K n))} (clear : Clears n x L)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {r : ℤ} (mem : (r : 𝓞 (K n)) * (allowance n x : 𝓞 (K n)) ∈ L^2) :
    IsIntegral ℤ ((r : ℂ) * (D s ^ 2 / squaredNormOfIso ℂ (s x))) := by
  have q : IsIntegral ℤ ((r : ℂ) * allowance n x * (weight C n x / d x ^ 2)) := by
    rw [weight,mass,sum_div,mul_sum]
    apply IsIntegral.sum
    intro i hi
    rw [← div_pow]
    simpa only [map_mul,map_intCast,map_natCast] using clear.square mem (mem_filter.mp hi).2
  have stage : IsIntegral ℤ (mass d (T n)) :=
    IsIntegral.sum _ fun j _ => (dim_integral C j).pow 2
  convert q.mul stage using 1
  rw [norm_eq C s,index_weight s x n,allowance,Nat.cast_mul,Nat.cast_pow,weight_relative]
  ring

theorem of_ideal_square (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (absorb : ∀ J : Ideal (𝓞 (K n)), J ^ 2 ∣ Ideal.span {scaledNorm n x} →
      (allowance n x : 𝓞 (K n)) ∈ J ^ 2) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨J,dv,clear⟩ := denominator_ideal n x
  simpa using clear.multiplier s (r := 1) (by simpa using absorb J dv)

/-- The global dimension times the orbit index, in the stage field. -/
def indexDimension (n : ℕ) (x : I) : 𝓞 (K n) :=
  ⟨⟨_, (K n).mul_mem ((K n).natCast_mem (k x n ^ 2)) (mass_mem n x)⟩,
    (isIntegral_algebraMap_iff («B» := ℂ)).mp
      ((isIntegral_natCast _).mul (IsIntegral.sum _ fun j _ => (dim_integral C j).pow 2))⟩

theorem indexDimension_val (n : ℕ) (x : I)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    emb (K n) (indexDimension n x) = (k x n : ℂ) * D s := by
  change ((k x n ^ 2 : ℕ) : ℂ) * weight C n x = _
  rw [index_weight s x n,Nat.cast_pow,sq,mul_assoc]

theorem Clears.global_multiplier {L : Ideal (𝓞 (K n))} (clear : Clears n x L)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {r : ℤ} (mem : (r : 𝓞 (K n)) * indexDimension n x ∈ L^2) :
    IsIntegral ℤ ((r : ℂ) * (D s ^ 2 / squaredNormOfIso ℂ (s x))) := by
  have q : IsIntegral ℤ ((r : ℂ) * ((k x n : ℂ) * D s) * (weight C n x / d x ^ 2)) := by
    rw [weight,mass,sum_div,mul_sum]
    apply IsIntegral.sum
    intro i hi
    rw [← div_pow,← indexDimension_val n x s,← map_intCast (emb (K n)),← map_mul]
    exact clear.square mem (mem_filter.mp hi).2
  convert q using 1
  rw [norm_eq C s,index_weight s x n]
  ring

theorem of_global_ideal_square (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (absorb : ∀ J : Ideal (𝓞 (K n)), J ^ 2 ∣ Ideal.span {scaledNorm n x} →
      indexDimension n x ∈ J ^ 2) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨J,dv,clear⟩ := denominator_ideal n x
  simpa using clear.global_multiplier s (r := 1) (by simpa using absorb J dv)

theorem of_squarefree_ideal (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (sf : Squarefree (Ideal.span {scaledNorm n x} : Ideal (𝓞 (K n)))) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_ideal_square n s
  intro J dv
  have unit := Ideal.isUnit_iff.mp (sf J (by rwa [← sq]))
  rw [unit,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  exact Submodule.mem_top

end CatLib.Frobenius.Tower.OrbitDegree
