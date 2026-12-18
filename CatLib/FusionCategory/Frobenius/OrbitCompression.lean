/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:22:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareKernel
public import CatLib.FusionCategory.Frobenius.PrimeSupport

/-! # Restricting fusion matrices to surviving coordinates

If a virtual combination of actors carries an orbit to a block and has
zero matrix on the surviving rows and columns, its dimension vanishes in the
original finite quotient. This conclusion retains nilpotent elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

local notation "N" => fusionMultiplicity ℂ
variable {R : Type} [CommRing R]


namespace PrimeOrbit

def entry (r : I → ℤ) (i j : I) : ℤ := ∑ a, r a * product a i j

/-- Each actor sends the source orbit into T, and its dual sends T back. -/
def Carries (a : I) (S T : Set I) : Prop :=
  ∀ i j, (B).Occurs a i j → (i ∈ S ↔ j ∈ T)

def Compression (w : I → R) : Prop :=
  ∀ (n : ℕ) (x : I) (T : Set I) (r : I → ℤ),
    (∀ a, r a ≠ 0 → Carries a (piece C (n+1) x) T) →
    (∀ i ∈ piece C (n+1) x, w i ≠ 0 → ∀ j ∈ T, w j ≠ 0 → entry r i j = 0) →
    value w r = 0

theorem Compression.square {w : SimpleClass C → R} (c : Compression w) :
  ∀ (n : ℕ) (x : I) (r : I → ℤ), (∀ a, r a ≠ 0 → a ∈ (B).upperCentralSeries (n+1)) →
    (∀ i ∈ piece C (n+1) x, w i ≠ 0 → ∀ j ∈ piece C (n+1) x, w j ≠ 0 → entry r i j = 0) →
    value w r = 0 := by
  intro n x r act
  apply c n x (piece C (n+1) x) r
  intro a nz i j ij
  have fwd : j ∈ piece C (n+1) i := ⟨a,act a nz,ij⟩
  exact ⟨fun h => trans (B) (closed_stage (B) _) h fwd,fun h =>
    trans (B) (closed_stage (B) _) h (back (B) (closed_stage (B) _) fwd)⟩

theorem piece_mul {n : ℕ} {x a i j : I} (ha : a ∈ (B).upperCentralSeries n)
    (hi : i ∈ piece C n x) (nz : N a.rep i.rep j.rep ≠ 0) : j ∈ piece C n x := by
  rw [← (piece_eq_iff _ _ _).mpr hi]
  exact ⟨a,ha,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr nz)⟩

theorem dual_nat (a i j : I) :
    N (fusionDualClass ℂ a).rep j.rep i.rep = N a.rep i.rep j.rep := by
  have eq := Perron.dual a i j
  unfold Perron.N at eq
  exact_mod_cast eq

end PrimeOrbit
namespace Residue
open PrimeOrbit
open scoped NumberField
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "K" => field (δ)
local notation "u" => lift (δ) (fun i => pivotalDimension_isIntegral ℂ p (SimpleClass.rep i))

include hs in
theorem compression (v : 𝓞 (K) →+* R) (onto : Function.Surjective v)
    (hd : v (∑ i : I, u i ^ 2) ≠ 0) (soc : ∀ r : R, r ≠ 0 → r ∣ v (∑ i : I, u i ^ 2)) :
    Compression (fun i => v (u i)) := by
  let := numberField (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep)
  intro n x T r act vanish
  let U := univ.filter (· ∈ T)
  let S := univ.filter (· ∈ piece C (n+1) x)
  let d := ∑ a : I, (r a : 𝓞 (K)) * u a
  suffices v d = 0 by simpa [d,value] using this
  apply cancel_square v onto hd soc
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨k,hk⟩ := graded_mass s x n
  let g := Nat.card (fusionUniversalGradingGroup ℂ C)
  have eq : (∑ i : I, u i ^ 2) = (g : 𝓞 (K)) * k * (∑ i ∈ S, u i ^ 2) := by
    apply injective (K)
    simp only [map_sum,map_pow,map_mul,map_natCast,lift_val]
    rw [← intrinsic_eq_spherical s p hs,hk,mul_assoc]
    simp_rw [pivotal_square p hs]
    rfl
  rw [eq,mul_left_comm]
  apply Ideal.mul_mem_left
  have row (a i : I) (W : Finset I) (closed : ∀ j, (B).Occurs a i j → j ∈ W) :
      ∑ j ∈ W, (N a.rep i.rep j.rep : 𝓞 (K)) * u j = u a * u i := by
    rw [sum_subset (subset_univ W) (by
      intro j _ hj
      have z : N a.rep i.rep j.rep = 0 := by
        by_contra nz
        exact hj (closed j ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr nz)))
      rw [z,Nat.cast_zero,zero_mul])]
    apply injective (K)
    simp only [map_sum,map_mul,map_natCast,lift_val]
    exact (pivotalDimension_sum_simples ℂ p _).symm.trans (pivotalDimension_tensor ℂ p _ _)
  have dual (a : I) : u (fusionDualClass ℂ a) = u a := by
    apply injective (K)
    rw [lift_val,lift_val]
    exact (pivotalDimension_dual_conj p a).trans (sphericalDimension_real p hs a.rep)
  apply square_mass v S U (u) (fun i j => (entry r i j : 𝓞 (K))) d
  · intro i hi
    simp only [entry,product,Int.cast_sum,Int.cast_mul,Int.cast_natCast,d,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases z : r a = 0
    · simp [z]
    have e := row a i U (fun j ij => mem_filter.mpr
      ⟨mem_univ _,(act a z i j ij).mp (mem_filter.mp hi).2⟩)
    simp only [mul_assoc,← mul_sum,e]
  · intro j hj
    simp only [entry,product,Int.cast_sum,Int.cast_mul,Int.cast_natCast,d,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases z : r a = 0
    · simp [z]
    have eq' := row (fusionDualClass ℂ a) j S (fun i ji => mem_filter.mpr
      ⟨mem_univ _,(act a z i j (((B).occurs_left_dual _ _ _).mpr ji)).mpr (mem_filter.mp hj).2⟩)
    simp only [dual_nat,dual] at eq'
    simp only [mul_assoc,← mul_sum,eq']
  · intro i hi ni j hj nj
    rw [vanish _ (mem_filter.mp hi).2 ni _ (mem_filter.mp hj).2 nj,Int.cast_zero]

end Residue
end CatLib.Frobenius.Tower
