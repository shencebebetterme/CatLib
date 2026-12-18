/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:02:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleDivisor
public import CatLib.FusionCategory.Frobenius.ResidueDegreeTest

/-! # A deleted triple forces a power of two for the whole residue degree

The localized vector has at most two available coordinates. Each
previous step of the tower can at most double the Frobenius period.
In characteristic two even this doubling is unnecessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}

theorem ResidueCharacter.lift_period [Fact l.Prime] [CharP K l] (c : ResidueCharacter V χ)
    (n k : ℕ) (fixed : ∀ a ∈ T (n+1), χ a ^ (l ^ k) = χ a) :
    ∀ a ∈ T n, χ a ^ (l ^ (if l = 2 then k else k + k)) = χ a := by
  let F := iterateFrobenius K l k
  intro a ha
  have sq : F (χ a) ^ 2 = χ a ^ 2 := by
    rw [← map_pow,show χ a ^ 2 = χ a * χ (fusionDualClass ℂ a) by rw [c.dual,pow_two],
      c.mul,map_sum]
    apply sum_congr rfl
    intro j _
    by_cases nz : N a.rep (fusionDualClass ℂ a).rep j.rep = 0
    · simp [nz]
    have occ : (B).Occurs a (fusionDualClass ℂ a) j := (Perron.occurs ..).mpr
      (by unfold Perron.N; exact Nat.cast_ne_zero.mpr nz)
    have mem : j ∈ T (n+1) := BasedRingData.Generated.of_mem ⟨a,ha,occ⟩
    rw [map_mul,map_natCast,show F (χ j) = χ j from fixed j mem]
  split
  next two =>
    change F (χ a) = χ a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact e
    have z : (2 : K) = 0 := by simpa [two] using CharP.cast_eq_zero K l
    rw [e,neg_eq_iff_add_eq_zero,← two_mul,z,zero_mul]
  rw [pow_add,pow_mul]
  change F (F (χ a)) = χ a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · rw [e,e]
  rw [e,map_neg,e,neg_neg]

theorem ResidueCharacter.full_period [Fact l.Prime] [CharP K l] (c : ResidueCharacter V χ)
    (n k : ℕ) (fixed : ∀ a ∈ T n, χ a ^ (l ^ k) = χ a) :
    ∀ a : I, χ a ^ (l ^ (if l = 2 then k else 2^n * k)) = χ a := by
  induction n generalizing k with
  | zero =>
    intro a
    simpa using fixed a (Set.mem_univ _)
  | succ n ih =>
    intro a
    have e := ih _ (c.lift_period n k fixed) a
    by_cases two : l = 2
    · simpa only [two,ite_true] using e
    simpa only [ite_eq_right two,pow_succ,mul_assoc,two_mul] using e

theorem Test.triple_period [Finite K] [CharP K l] (t : Test V l)
    (c : ResidueCharacter V χ) (out : x ∉ V)
    (small : (univ.filter (· ∈ piece C (n+1) x)).card ≤ 3) :
    ∀ a : I, χ a ^ (l ^ (if l = 2 then 2 else 2^(n+2))) = χ a := by
  let hp : Fact l.Prime := ⟨t.prime⟩
  let := ZMod.algebra K l
  let k := finrank (ZMod l) (actorField l χ n)
  have bound : k ≤ (survivors V n x).card :=
    (Nat.le_add_right _ _).trans (t.field_rank c (Set.Subset.refl _) n x)
  have lt : (survivors V n x).card < (univ.filter (· ∈ piece C (n+1) x)).card := by
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩,fun sub => out ?_⟩
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,(piece_eq_iff _ _ _).mp rfl⟩))).2.2
  have pos : 0 < k := finrank_pos
  have fixed (a : I) (ha : a ∈ T (n+1)) : χ a ^ (l ^ 2) = χ a := by
    have f : χ a ^ (l ^ k) = χ a := actor_period ha
    rcases (show k = 1 ∨ k = 2 by omega) with e|e
    · rw [e,pow_one] at f
      rw [pow_two l,pow_mul,f,f]
    rwa [e] at f
  simpa only [pow_succ _ (n+1)] using c.full_period (l := l) (n+1) 2 fixed

end PrimeOrbit
end CatLib.Frobenius.Tower
