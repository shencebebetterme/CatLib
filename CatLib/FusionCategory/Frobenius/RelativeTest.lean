/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:50:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeUnitStage
public import CatLib.FusionCategory.Frobenius.RelativeBlock

/-! # Simultaneous relative tests for a counterexample to Theorem 1.1 -/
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
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}


theorem block_square (test : ScalarTest s V l b) (pr : l.Prime) (sub : V ⊆ bad C x) (n : ℕ) :
    l ^ 2 ∣ blockSize n x := by
  obtain ⟨P,pm,mem,block⟩ := block_test test pr
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have dv := pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2
  rw [← map_pow] at dv
  exact dv.trans (Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans (block.square n)))

def SubfieldTest (x : I) (V : Set I) (l : ℕ) : Prop :=
  (∀ n, l ^ 2 ∣ blockSize n x) ∧
  ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
    ∀ n (H : IntermediateField ℚ ℂ), H ≤ K n →
      MovesOver (K n) H P ∨
        (l ^ (finrank ℚ (K n) / finrank ℚ H * 2) ∣ blockSize n x ∧
          ∀ y, StableOn n y V H → space (piece C n y ∩ V) = orbitSpan n y ∧
            (y ∉ V → finrank ℚ (orbitSpan n y) + degree (unitActors n y) ≤ (O n y).card))

theorem subfield_test (test : ScalarTest s V l b) (pr : l.Prime) (sub : V ⊆ bad C x) :
    SubfieldTest x V l := by
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test pr
  refine ⟨block_square test pr sub,P,place.1,place.2.1,fun n H le => ?_⟩
  by_cases move : MovesOver (K n) H P
  · exact Or.inl move
  refine Or.inr ⟨relative_block test place pr le move sub,fun y stable => ?_⟩
  have span := relative_span test place le stable move
  exact ⟨span,fun out => large_of_same_span test out span⟩

theorem relative_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ l : ℕ, l.Prime ∧ (∀ n, l ^ 2 ∣ blockSize n x) ∧
      ∀ n (H : IntermediateField ℚ ℂ), H ≤ dimField (unitActors n x) →
        SplitsAbove (K n) H l ∨
          (l ^ (finrank ℚ (K n) / finrank ℚ H * 2) ∣ blockSize n x ∧
            space (piece C n x ∩ bad C x) = orbitSpan n x ∧
            finrank ℚ (orbitSpan n x) + degree (unitActors n x) ≤ (O n x).card) := by
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨sq,P,pm,mem,all⟩ := subfield_test test pr sub
  refine ⟨l,pr,sq,fun n H le => ?_⟩
  rcases all n H (le.trans (units_le n x)) with move|⟨dv,sp⟩
  · exact Or.inl (move.splits pm mem)
  obtain ⟨eq,card⟩ := sp x fun t ht => units_stable test n x t (le ht)
  refine Or.inr ⟨dv,le_antisymm (space_subset Set.inter_subset_left) ?_,card out⟩
  rw [← eq]
  exact space_subset (Set.inter_subset_inter_right _ sub)

theorem of_no_unit_split (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (small : (O n x).card < finrank ℚ (orbitSpan n x) + degree (unitActors n x))
    (exclude : ∀ l : ℕ, l.Prime → l ^ 2 ∣ blockSize n x →
      ¬ SplitsAbove (K n) (dimField (unitActors n x)) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨l,pr,sq,all⟩ := relative_failure s fail
  exact small.not_ge ((all n _ le_rfl).resolve_left (exclude l pr (sq n))).2.2

theorem of_relative_block (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (le : H ≤ K n) (exclude : ∀ l : ℕ, l.Prime → l ^ 2 ∣ blockSize n x →
      ¬ SplitsAbove (K n) H l ∧ ¬ l ^ (finrank ℚ (K n) / finrank ℚ H * 2) ∣ blockSize n x) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,_,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨sq,P,pm,mem,all⟩ := subfield_test test pr sub
  obtain ⟨one,low⟩ := exclude l pr (sq n)
  exact low ((all n H le).resolve_left fun move => one (move.splits pm mem)).1

end CatLib.Frobenius.Tower.OrbitDegree
