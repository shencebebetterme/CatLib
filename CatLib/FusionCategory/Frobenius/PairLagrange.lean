/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:14:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralActor
public import CatLib.FusionCategory.Grading.NilpotentMass

/-! # A categorical index for a single large actor

When all but one simple are too small to mix a pair, the remaining
labels must form a fusion subcategory in a counterexample. Its order
divides the order of the acting stage.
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
local notation "U" n:arg => (univ.filter (· ∈ T n))

theorem pair_lagrange (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    {m : ℕ} (hm : mass f (T (n+1)) = m) (small : m < 162) :
    ∃ t : ℕ, 9 ≤ t ∧ t^2 < m ∧ (m - t^2 ∣ m) ∧
      ∃ a : I, a ∈ T (n+1) ∧ f a = t ∧ (B).Occurs a x y ∧
      ∃ S : ClosedSimpleClasses ℂ C, S.mem = {b ∈ T (n+1) | b ≠ a} ∧ S.fpDim = ↑(m-t^2) := by
  obtain ⟨a,ha,mix⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
  obtain ⟨t,ht⟩ := weak_stage_nat weak ha
  have low : 9 ≤ t := by
    have bd := weak_pair_bound weak s ne pair ha mix fail
    rw [ite_eq_left even,ht] at bd
    exact_mod_cast (le_add_of_nonneg_right (nonneg a y y)).trans bd
  let G := {b ∈ T (n+1) | b ≠ a}
  have inside : G ⊆ T (n+1) := fun _ h => h.1
  have mem : a ∈ U (n+1) := mem_filter.mpr ⟨mem_univ _,ha⟩
  have rem : (m : ℝ) = (t : ℝ)^2 + ∑ i ∈ (U (n+1)).erase a, f i ^ 2 := by
    rw [← hm,mass,← add_sum_erase _ _ mem,ht]
  have bound (b : I) (hb : b ∈ G) : f b < 9 := by
    have e := single_le_sum (f := fun i : I => f i ^ 2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hb.2,mem_filter.mpr ⟨mem_univ _,hb.1⟩⟩ : b ∈ (U (n+1)).erase a)
    have lo : (9 : ℝ) ≤ t := by exact_mod_cast low
    have hi : (m : ℝ) < 162 := by exact_mod_cast small
    nlinarith
  have no : ¬ T (n+1) ⊆ (B).Generated G := by
    intro gen
    apply fail
    apply weak_pair_generators weak s ne pair inside gen
    intro b hb
    rw [ite_eq_left even]
    exact (bound b hb).trans_le (le_add_of_nonneg_right (nonneg ..))
  let S := ClosedSimpleClasses.generated ℂ G
  let A := ClosedSimpleClasses.generated ℂ (T (n+1))
  have sub : ∀ {i}, S.mem i → i ∈ T (n+1) := fun {_} h =>
    (B).generated_subset (closed_stage (B) _) inside h
  have sEq : S.mem = G := by
    refine Set.Subset.antisymm (fun b hb => ⟨sub hb,?_⟩) (fun _ h => BasedRingData.Generated.of_mem h)
    rintro rfl
    apply no
    intro i hi
    by_cases e : i = b
    · subst i; exact hb
    exact .of_mem ⟨hi,e⟩
  have aEq : A.mem = T (n+1) := Set.Subset.antisymm
    ((B).generated_subset (closed_stage (B) _) (Set.Subset.refl _)) (fun _ h => BasedRingData.Generated.of_mem h)
  have le : S ≤ A := fun i h => BasedRingData.Generated.of_mem (sub h)
  have v : A.fpDim = m := by
    rw [ClosedSimpleClasses.fpDim_eq_sum,aEq]
    exact hm
  have u : (m : ℝ) = (t : ℝ)^2 + S.fpDim := by
    rw [ClosedSimpleClasses.fpDim_eq_sum,sEq,rem]
    congr 2
    ext i
    simp [G,and_comm]
    rfl
  have lt : t^2 < m := by
    have h : (t : ℝ)^2 < m := by linarith [S.fpDim_pos]
    exact_mod_cast h
  refine ⟨t,low,lt,?_,a,ha,ht,mix,S,sEq,by rw [Nat.cast_sub lt.le,Nat.cast_pow]; linarith⟩
  apply dvd_of_integral_natCast_div (K := ℝ) (Nat.sub_pos_of_lt lt).ne'
  rw [Nat.cast_sub lt.le,Nat.cast_pow,show (m : ℝ) - t^2 = S.fpDim by linarith,← v]
  exact ClosedSimpleClasses.relativeIndex_integral le

end Perron
end CatLib.Frobenius.Tower
