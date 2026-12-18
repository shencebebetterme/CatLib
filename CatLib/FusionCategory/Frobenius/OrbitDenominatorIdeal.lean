/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:12:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceSpan
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # A common denominator ideal for an entire adjoint orbit

The product of any two entries of a normalized row is divisible by
the diagonal entry. In a Dedekind domain this gives a common
denominator whose *square* divides the principal diagonal ideal.
-/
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
open scoped NumberField Pointwise

theorem row_ideal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {J : Type*} (u : J → R) (i : J) (ne : u i ≠ 0)
    (prod : ∀ j k, u i ∣ u j * u k) :
    ∃ L : Ideal R, L ^ 2 ∣ Ideal.span {u i} ∧
      ∀ r : R, r ∈ L ↔ ∀ j, u i ∣ r * u j := by
  let U := Ideal.span (Set.range u)
  have mem (j : J) : u j ∈ U := Ideal.subset_span (Set.mem_range_self j)
  have pos : 0 < U := bot_lt_iff_ne_bot.mpr fun z => ne (Ideal.mem_bot.mp (z ▸ mem i))
  obtain ⟨L,eq⟩ := Ideal.dvd_span_singleton.mpr (mem i)
  have le : U * U ≤ Ideal.span {u i} := by
    rw [show U = Ideal.span (Set.range u) from rfl,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr (prod j k)
  rw [eq,mul_le_mul_iff_of_pos_left pos] at le
  refine ⟨L,?_,fun r => ⟨fun hr j => ?_,fun h => ?_⟩⟩
  · rw [eq,sq]
    exact mul_dvd_mul (Ideal.dvd_iff_le.mpr le) dvd_rfl
  · rw [← Ideal.mem_span_singleton,eq,mul_comm r]
    exact Ideal.mul_mem_mul (mem j) hr
  · apply Ideal.dvd_span_singleton.mp
    apply Ideal.dvd_iff_le.mpr
    rw [← mul_le_mul_iff_of_pos_left pos,← eq]
    change Ideal.span (Set.range u) * _ ≤ _
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr (by simpa only [mul_comm] using h j)

theorem ideal_square_norm {E : IntermediateField ℚ ℂ} [NumberField E]
    {L : Ideal (𝓞 E)} {a : 𝓞 E} (dv : L ^ 2 ∣ Ideal.span {a}) :
    Ideal.absNorm L ^ 2 ∣ (Algebra.norm ℤ a).natAbs := by
  rw [← Ideal.absNorm_span_singleton,← map_pow]
  exact map_dvd Ideal.absNorm dv

local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "h" => relativeMass (B) (hu)
local notation "k" => orbitIndex (B)
local notation "D" => categoricalDimOfIso ℂ

theorem relative_ne (n : ℕ) (x : I) : (h x n : ℂ) ≠ 0 := by
  have ne := mass_ne n x
  rw [weight_relative] at ne
  exact left_ne_zero_of_mul ne

theorem relative_same (hy : y ∈ piece C n x) : h y n = h x n := by
  have eq : weight C n y = weight C n x := by rw [weight,weight,(piece_eq_iff ..).mpr hy]
  rw [weight_relative,weight_relative] at eq
  exact_mod_cast mul_right_cancel₀ (mass_stage_ne_zero n) eq

def scaledProduct (hy : y ∈ piece C n x) : 𝓞 (K n) :=
  ⟨⟨_,(K n).div_mem (product_mem hy) ((K n).natCast_mem (h x n))⟩,
    (isIntegral_algebraMap_iff («B» := ℂ)).mp (orbit_product_integral hy)⟩

def scaledNorm (n : ℕ) (x : I) : 𝓞 (K n) :=
  scaledProduct ((piece_eq_iff n x x).mp rfl)

theorem scaled_val (hy : y ∈ piece C n x) :
    emb (K n) (scaledProduct hy) = d x * d y / (h x n : ℂ) := rfl

theorem scaled_norm_val (n : ℕ) (x : I) :
    emb (K n) (scaledNorm n x) = d x ^ 2 / (h x n : ℂ) := by
  rw [sq]
  rfl

theorem scaled_norm_ne (n : ℕ) (x : I) : emb (K n) (scaledNorm n x) ≠ 0 := by
  rw [scaled_norm_val]
  exact div_ne_zero (pow_ne_zero _ ((signed_weights C).nonzero x)) (relative_ne n x)

theorem scaled_pair {z : I} (hy : y ∈ piece C n x) (hz : z ∈ piece C n x) :
    scaledNorm n x ∣ scaledProduct hy * scaledProduct hz := by
  have yz := (piece_eq_iff n z y).mp (((piece_eq_iff ..).mpr hz).trans
    ((piece_eq_iff ..).mpr hy).symm)
  refine ⟨scaledProduct yz,injective (K n) ?_⟩
  rw [map_mul,map_mul,scaled_norm_val,scaled_val,scaled_val,scaled_val,relative_same hy]
  ring

theorem scaled_divides (hy : y ∈ piece C n x) (r : 𝓞 (K n)) :
    scaledNorm n x ∣ r * scaledProduct hy ↔
      IsIntegral ℤ (emb (K n) r * (d y / d x)) := by
  rw [divides_iff _ _ _ (scaled_norm_ne n x),map_mul,scaled_val,scaled_norm_val]
  have dx := (signed_weights C).nonzero x
  have hn := relative_ne n x
  field_simp

def Clears (n : ℕ) (x : I) (L : Ideal (𝓞 (K n))) : Prop :=
  ∀ r : 𝓞 (K n), r ∈ L ↔ ∀ y ∈ piece C n x,
    IsIntegral ℤ (emb (K n) r * (d y / d x))

theorem denominator_ideal (n : ℕ) (x : I) :
    ∃ L : Ideal (𝓞 (K n)), L ^ 2 ∣ Ideal.span {scaledNorm n x} ∧ Clears n x L := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  let J := ↥(piece C n x)
  let u := fun j : J => scaledProduct j.property
  let i : J := ⟨x,(piece_eq_iff n x x).mp rfl⟩
  have ne : u i ≠ 0 := by
    change scaledNorm n x ≠ 0
    intro zero
    exact scaled_norm_ne n x (by rw [zero,map_zero])
  obtain ⟨L,dv,eq⟩ := row_ideal u i ne (fun j t => scaled_pair j.property t.property)
  refine ⟨L,dv,fun r => (eq r).trans ⟨fun hr y hy => ?_,fun hr j => ?_⟩⟩
  · exact (scaled_divides hy r).mp (hr ⟨y,hy⟩)
  · exact (scaled_divides j.property r).mpr (hr _ j.property)

end CatLib.Frobenius.Tower.OrbitDegree
