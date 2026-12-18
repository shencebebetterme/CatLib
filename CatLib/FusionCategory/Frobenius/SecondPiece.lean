/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:54:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossOrbit
public import CatLib.FusionCategory.Frobenius.PairBound650

/-! # A self-dual tensor generator has the same first and second adjoint orbits

Each constituent of its square fixes the generator's second orbit.
Generation propagates this along all odd powers.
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
local notation "γ" => fusionUniversalGrading ℂ C

private theorem power_step (x y : I) (n : ℕ)
    (h : (B).basis.repr ((B).basis x ^ (n+1)) y ≠ 0) :
    ∃ j, (B).basis.repr ((B).basis x ^ n) j ≠ 0 ∧ (B).Occurs x j y := by
  change (B).basis.coord y _ ≠ 0 at h
  rw [pow_succ',← (B).basis.sum_repr ((B).basis x ^ n),mul_sum,map_sum] at h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [mul_smul_comm,map_smul,smul_eq_mul] at hj
  exact ⟨j,left_ne_zero_of_mul hj,right_ne_zero_of_mul hj⟩

/-- A subset containing the generator and stable under the constituents
of its square contains the entire odd component. -/
theorem odd_subset (x : I) (gen : IsTensorGenerator x.rep) (odd : (γ).degree x ≠ 1)
    (S : Set I) (start : x ∈ S)
    (step : ∀ a, (B).Occurs x x a → ∀ j ∈ S, ∀ y, (B).Occurs a j y → y ∈ S)
    (sd : δ x = x) : piece C 1 x ⊆ S := by
  intro y hy
  rw [first_piece] at hy
  change (γ).degree y = (γ).degree x at hy
  obtain ⟨n,h⟩ := (isTensorGenerator_iff_powerGenerates ℂ x.rep).mp gen y
  rw [fusionObjectClass_rep] at h
  change (B).basis.repr ((B).basis x ^ n) y ≠ 0 at h
  induction n using Nat.twoStepInduction generalizing y with
  | zero =>
    rw [pow_zero,← show (B).basis (u) = 1 from fusionClassBasis_unit ℂ] at h
    by_cases e : y = (u)
    · exact (odd (by rw [← hy,e,(γ).degree_unit])).elim
    simp [Module.Basis.repr_self,e] at h
  | one =>
    by_cases e : y = x
    · subst y; exact start
    simp [Module.Basis.repr_self,e] at h
  | more n ih _ =>
    obtain ⟨z,hz,zy⟩ := power_step x y _ h
    obtain ⟨j,hj,jz⟩ := power_step x z _ hz
    obtain ⟨a,ha,ay⟩ := ((B).occurs_assoc x x j y).mpr ⟨z,jz,zy⟩
    have t : a ∈ T 1 := BasedRingData.Generated.of_mem
      ⟨x,Set.mem_univ _,by change (B).Occurs x (δ x) a; rwa [sd]⟩
    have neutral : (γ).degree a = 1 := ((B).universalDegree_eq_one_iff (hu) a).mpr t
    have deg : (γ).degree y = (γ).degree j := by rw [(γ).mul_degree _ _ _ ay,neutral,one_mul]
    exact step a ha j (ih (deg.symm.trans hy) hj) y ay

theorem square_fixes {x a : I} (sd : δ x = x) (ha : (B).Occurs x x a)
    {n : ℕ} (t : a ∈ T n) {j y : I} (hj : j ∈ piece C (n+1) x) (h : (B).Occurs a j y) :
    y ∈ piece C (n+1) x := by
  have loop : (B).Occurs a x x := ((B).occurs_right_dual a x x).mpr
    (by change (B).Occurs x (δ x) a; rwa [sd])
  exact (translate (B) (hu) (closed_stage (B) n) t loop h).mp hj

theorem second_piece (x : I) (gen : IsTensorGenerator x.rep)
    (sd : δ x = x) (odd : (γ).degree x ≠ 1) : piece C 2 x = piece C 1 x := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨a,ha,h⟩
    exact ⟨a,ad_le (B) (closed_stage (B) 1) ha,h⟩
  apply odd_subset x gen odd _ ((piece_eq_iff ..).mp rfl) _ sd
  intro a ha j hj y h
  have t : a ∈ T 1 := BasedRingData.Generated.of_mem
    ⟨x,Set.mem_univ _,by change (B).Occurs x (δ x) a; rwa [sd]⟩
  exact square_fixes sd ha t hj h

theorem of_second_pair (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 2 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (small : mass Perron.f (T 1) < 650) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have dx : δ x = x := by
    let := simple_rightDual ℂ x.rep
    simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨sd.symm⟩
  rw [second_piece x gen dx (generator_nontrivial x gen two)] at pair
  exact Perron.of_first_pair_below_650 s two ne pair weak small

end CatLib.Frobenius.Tower
