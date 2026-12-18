/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:48:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorIdeal

/-! # A single scalar test for the entire finite reduction

Apply the complementary ideal argument to all elements of the
kernel at once. The socle condition gives the reverse implication.
The scalar is allowed to be fractional.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset IntrinsicSphericalization
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

namespace Residue

theorem scalar_kernel (K : IntermediateField ℚ ℂ) [NumberField K]
    {R : Type} [CommRing R] (v : 𝓞 K →+* R) (onto : Function.Surjective v)
    {x D : 𝓞 K} (hx : v x = 0) (nx : emb K x ≠ 0) (hd : v D ≠ 0)
    (soc : ∀ r : R, r ≠ 0 → r ∣ v D) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ t : 𝓞 K, v t = 0 ↔ IsIntegral ℤ (emb K t / a) := by
  let J := RingHom.ker v
  have ex : ∃ a : ℂ, (∀ i : J, IsIntegral ℤ (emb K i.val / a)) ∧
      ¬ IsIntegral ℤ (emb K D / a) := by
    by_contra! no
    exact hd (ideal_transfer K J (x := x) hx nx (fun i : J => i.val) D no
      (fun i => i.property))
  obtain ⟨a,killed,live⟩ := ex
  have nz : a ≠ 0 := fun e => live (by rw [e,div_zero]; exact isIntegral_zero)
  refine ⟨a,nz,fun t => ⟨fun h => killed ⟨t,h⟩,fun h => ?_⟩⟩
  by_contra nt
  obtain ⟨b,hb⟩ := soc _ nt
  obtain ⟨r,rfl⟩ := onto b
  have eq : D - t*r ∈ J := by
    change v (D - t*r) = 0
    rw [map_sub,map_mul,hb,sub_self]
  have sub := killed ⟨_,eq⟩
  change IsIntegral ℤ (emb K (D - t*r) / a) at sub
  rw [map_sub,map_mul,sub_div,mul_div_right_comm] at sub
  apply live
  have ri : IsIntegral ℤ (emb K r) := (NumberField.RingOfIntegers.isIntegral r).map (emb K).toIntAlgHom
  simpa only [sub_add_cancel] using sub.add (h.mul ri)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "d" => IntrinsicSphericalization.simpleDimension C

structure ScalarTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (V : Set I) (l : ℕ) (a : ℂ) : Prop where
  nz : a ≠ 0
  support : ∀ i : I, i ∉ V ↔ IsIntegral ℤ (d i / a)
  global : ∀ m : ℤ, IsIntegral ℤ ((m : ℂ) * categoricalDimOfIso ℂ s / a) ↔ (l : ℤ) ∣ m

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "K" => field (δ)
local notation "u" => lift (δ) (fun i => pivotalDimension_isIntegral ℂ p (SimpleClass.rep i))

include hs in
theorem scalar_test (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {R : Type} [CommRing R] (v : 𝓞 (K) →+* R) (onto : Function.Surjective v)
    {x : I} (hx : v (u x) = 0)
    (hd : v (∑ i : I, u i^2) ≠ 0) (soc : ∀ r : R, r ≠ 0 → r ∣ v (∑ i : I, u i^2))
    {l : ℕ} (van : (l : R) * (∑ i : I, v (u i) ^ 2) = 0)
    (units : ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : R)) :
    ∃ a, ScalarTest s {i | v (u i) ≠ 0} l a := by
  let := numberField (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep)
  have nx : emb (K) (u x) ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app _)
  obtain ⟨a,nz,eq⟩ := scalar_kernel (K) v onto hx nx hd soc
  refine ⟨a,nz,fun i => ?_,fun m => ?_⟩
  · have h := eq (u i)
    rw [lift_val] at h
    simp only [Set.mem_ofPred_eq,not_ne_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with e|e
    · rwa [e] at h
    rw [e,neg_div] at h
    exact h.trans ⟨fun h' => by simpa using h'.neg,fun h' => h'.neg⟩
  let D := ∑ i : I, u i ^ 2
  have val : emb (K) D = categoricalDimOfIso ℂ s := by
    simp only [D,map_sum,map_pow,lift_val,intrinsic_eq_spherical s p hs]
  rw [← val,← map_intCast (emb (K)) m,← map_mul,← eq,map_mul,map_intCast]
  constructor
  · exact fun e => by_contra fun no => hd ((units m no).mul_right_eq_zero.mp e)
  rintro ⟨t,rfl⟩
  rw [Int.cast_mul,Int.cast_natCast,mul_comm (l : R),mul_assoc]
  simp only [D,map_sum,map_pow,van,mul_zero]

end Residue
end CatLib.Frobenius.Tower
