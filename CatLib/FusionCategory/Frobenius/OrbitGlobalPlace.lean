/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:31:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitSinglePlace
public import CatLib.FusionCategory.Frobenius.StageField
public import CatLib.FusionCategory.Frobenius.PairedMinors

/-! # The one-prime alternative in the global FP dimension field -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue DeligneExchange PrimeOrbit
open scoped IntermediateField
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "E" => ℚ⟮(F)⟯
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

theorem one_place_card (test : ScalarTest s V l b) (pr : l.Prime)
    (one : SinglePlace (K (n+1)) l) (x : I) :
    finrank ℚ (orbitSpan (n+1) x) ≤ (survivors V n x).card := by
  refine (visible_card pr (n+1) x).trans (card_le_card ?_)
  intro y hy
  obtain ⟨_,mem,seen⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ _,mem,one_place_survives test pr one seen⟩

def PlaceTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  SinglePlace (E) l → ∀ n x,
    space (piece C (n+1) x ∩ V) = orbitSpan (n+1) x ∧
    finrank ℚ (E) ≤ (survivors V n x).card ∧
    (x ∉ V →
      finrank ℚ (E) + 2 ≤ (O (n+1) x).card ∧
      IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (l : ℂ)^2) ∧
      ∀ y ∈ piece C (n+1) x, (l : ℤ) ∣ (entry (n+1) x y).num)

theorem place_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (test : ScalarTest s V l b) (t : PrimeOrbit.Test V l) :
    PlaceTest s V l := by
  intro one n x
  have stage : SinglePlace (K (n+1)) l := by rwa [field_eq_global p hs n]
  have size := one_place_card test t.prime stage x
  rw [orbit_degree_global p hs] at size
  refine ⟨one_place_span test t.prime stage x,size,fun out =>
    ⟨?_,one_place_square test t.prime out stage,fun _ => one_place_entry test t.prime out stage⟩⟩
  have bound := card_le_card (surviving_subset loop t out n)
  rw [remaining_card] at bound
  obtain ⟨j,hj,hit,_⟩ := t.meets n x
  have pos : 0 < (survivors V n x).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hit⟩⟩
  omega

end CatLib.Frobenius.Tower.OrbitDegree
