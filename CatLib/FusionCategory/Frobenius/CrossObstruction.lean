/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:00:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCommutation
public import CatLib.FusionCategory.Frobenius.MixedCuts

/-! # Simultaneous restrictions on a self-dual generator

All left and right depths use the same support and rational prime
in the signed tests. A two-label orbit must either be the entire
odd component or receive a proper refinement after the second step.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

structure CrossObstruction (x : I) (V : Set I) (l : ℕ) : Prop where
  prime : l.Prime
  projected : ProjectedTest V
  signed : ∀ n, ObstructionSet C n x V
  edges : ∀ n y, SignedOrbit (T n) y V
  test : SignedElimination.PrimeTest V l
  first : piece C 2 x = piece C 1 x
  dual : ∀ n y, piece C (n+1) x = {x,y} → δ y = y
  commutes : ∀ n y, piece C (n+1) x = {x,y} → ∀ a ∈ insert y (T (n+1)),
    ∀ j : I, fusionMultiplicity ℂ x.rep a.rep j.rep = fusionMultiplicity ℂ a.rep x.rep j.rep
  split : ∀ n y, piece C (n+1) x = {x,y} →
    (piece C 1 x = {x,y} ∧ (IsWeaklyIntegralFusion (C := C) ℂ → 650 ≤ mass Perron.f (T 1))) ∨
    (2 ≤ n ∧ ∃ a ∈ T 1, a ∉ T n ∧ (B).Occurs x x a ∧ (B).Occurs a x x ∧
      ∃ z ∉ ({x,y} : Set I), (B).Occurs a x z)

theorem CrossObstruction.meets {x : I} {V : Set I} {l : ℕ} (h : CrossObstruction x V l)
    (n m : ℕ) (y : I) :
    ∃ j ∈ piece C n y, δ j ∈ piece C m (δ y) ∧ j ∈ V := by
  obtain ⟨j,⟨a,b⟩,c⟩ := h.test.meets_overlap h.prime n m y
  exact ⟨j,a,b,c⟩

/-- On a pair the common prime divides the full mixed content even after
allowing the orbit index and any second index in the square test. -/
theorem CrossObstruction.content {x : I} {V : Set I} {l : ℕ} (h : CrossObstruction x V l)
    {n : ℕ} {y : I} (pair : piece C n x = {x,y}) :
    (l : ℤ) ∣ PairBlock.signedContent y x ∧
    ∀ m (z : I) (t : ℤ), PairBlock.signedContent y x ^ 2 ∣ t * k x n * k z m → (l : ℤ) ∣ t := by
  have out := (h.signed n).outside
  have only (i : I) (hi : i ∈ piece C n x) (vi : i ∈ V) : i = y := by
    rw [pair] at hi
    exact (show i = x ∨ i = y from hi).resolve_left fun e => out (e ▸ vi)
  obtain ⟨j,hj,vj⟩ := (h.signed n).meets x
  obtain rfl := only j hj vj
  have hx : x ∈ piece C n x := (piece_eq_iff ..).mp rfl
  exact ⟨h.test.mixed_content hx out ⟨hj,vj⟩ only,h.test.mixed_index hx out hj only⟩

theorem cross_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V ⊆ bad C x, ∃ l, CrossObstruction x V l := by
  obtain ⟨V,sub,l,prime,pr,obs,edges,test⟩ := SignedElimination.simultaneous s x fail
  have dx : δ x = x := by
    let := simple_rightDual ℂ x.rep
    simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨sd.symm⟩
  have odd := generator_nontrivial x gen two
  have first := second_piece x gen dx odd
  refine ⟨V,sub,l,prime,pr,obs,edges,test,first,fun _ _ pair => pair_dual s pair dx fail,?_,?_⟩
  · intro n y pair a ha j
    exact Classical.byContradiction fun e => fail (of_pair_noncommuting s pair dx ⟨a,ha,j,e⟩)
  intro n y pair
  by_cases equal : piece C 1 x ⊆ piece C (n+1) x
  · have back : piece C (n+1) x ⊆ piece C 1 x := by
      clear equal pair
      induction n with
      | zero => exact Set.Subset.refl _
      | succ n ih =>
        rintro j ⟨a,ha,h⟩
        exact ih ⟨a,ad_le (B) (closed_stage (B) (n+1)) ha,h⟩
    have one := (Set.Subset.antisymm equal back).trans pair
    refine .inl ⟨one,fun weak => le_of_not_gt fun small => fail
      (Perron.of_first_pair_below_650 s two ?_ one weak small)⟩
    intro e
    obtain ⟨j,hj,bad⟩ := (obs 1).meets x
    rw [one,← e] at hj
    exact (obs 1).outside (by simpa using (show j = x by simpa using hj) ▸ bad)
  have escape := pair_cube_escape s gen dx odd pair equal fail
  rw [pair] at escape
  refine .inr ⟨?_,escape⟩
  by_contra! h
  apply equal
  interval_cases n
  · exact Set.Subset.refl _
  · rw [show 1+1 = (2 : ℕ) from rfl,first]

end CatLib.Frobenius.Tower
