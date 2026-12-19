/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:42:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalConjugates

/-! # How many independent ratios retain a denominator at the obstruction prime? -/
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

local notation "k" => orbitIndex (B)

/-- Labels whose ratios to the test object still have an l-denominator
after multiplication by the orbit index. -/
def denominators (x : I) (n : ℕ) (y : I) (l : ℕ) : Set I :=
  {i | ¬ ∃ m : ℤ, ¬ (l : ℤ) ∣ m ∧
    IsIntegral ℤ ((m : ℂ) * (k y n : ℂ) * d i / d x)}

theorem denominators_subset (x : I) (n : ℕ) (y : I) (pr : l.Prime) :
    denominators x n y l ⊆ bad C x := by
  intro i hi h
  apply hi
  refine ⟨1,(Nat.prime_iff_prime_int.mp pr).not_dvd_one,?_⟩
  rw [Int.cast_one,one_mul,mul_div_assoc]
  exact (isIntegral_natCast _).mul h

theorem denominator_pivots (test : ScalarTest s V l b) (out : x ∉ V) (pr : l.Prime)
    (n : ℕ) (y : I) : Pivots n y b l (denominators x n y l) := by
  intro i hi h
  obtain ⟨m,nz,div⟩ := not_not.mp h
  obtain ⟨u,v,e⟩ := (Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr nz
  refine ⟨fun j => if j = i then v*m else 0,?_,?_⟩
  · unfold KilledRow
    rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
    · simp only [ite_true,Int.cast_mul]
      convert (isIntegral_intCast v).mul (div.mul ((test.support x).mp out)) using 1
      rw [div_mul_div_cancel₀ ((signed_weights C).nonzero x)]
      ring
    intro j _ ne
    simp [ne]
  intro j _ _
  by_cases hji : j = i
  · simp only [hji,ite_true]
    exact ⟨u,by linear_combination -e⟩
  simp [hji]

theorem denominators_stable (x : I) (n : ℕ) (y : I) (l : ℕ) :
    StableOn n y (denominators x n y l) (dimField (unitActors n y)) := by
  rw [show unitActors n y = {a | (unitStage n y).mem a} from Set.ext fun _ => unitStage_iff.symm]
  apply stable_of_action (S := unitStage n y)
  rintro i ⟨hi,hit⟩ j hj
  obtain ⟨mem,_,ratio⟩ := inside hi hj
  refine ⟨mem,?_⟩
  rintro ⟨m,nz,div⟩
  apply hit
  refine ⟨m,nz,?_⟩
  convert div.mul ratio using 1
  have dj := (signed_weights C).nonzero j
  field_simp

/-- One obstruction forces these lower bounds simultaneously over all
orbits, even orbits not containing the test object. -/
def DenominatorRanks (x : I) (l : ℕ) (P : Ideal (Zbar)) : Prop :=
  ∀ n y, (¬ MovesOver (K n) (dimField (unitActors n y)) P →
    space (piece C n y ∩ denominators x n y l) = orbitSpan n y) ∧
    ∀ (m : ℕ) (ρ : Fin m → A), Separated (C := C) n ρ →
      (∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r))) →
      ∀ H : IntermediateField ℚ ℂ, H ≤ dimField (unitActors n y) →
        (∀ r, H ≤ fixedBy (ρ r)) →
        finrank ℚ H * m ≤ degree (piece C n y ∩ denominators x n y l)

theorem denominator_ranks (test : ScalarTest s V l b) (out : x ∉ V) (pr : l.Prime)
    (place : AtPlace s b l P) : DenominatorRanks x l P := by
  intro n y
  have piv := denominator_pivots test out pr n y
  have stable := denominators_stable x n y l
  constructor
  · intro stay
    refine le_antisymm (space_subset Set.inter_subset_left) ?_
    exact pivot_span place (units_le n y) stay piv _ stable
      fun i hi hit => member (U := piece C n y ∩ denominators x n y l) ⟨hi,hit⟩
  intro m ρ sep same H le fix
  simpa only [Fintype.card_fin] using local_relative_degree place sep same piv
    (H := H) (fun t ht => stable t (le ht)) fix


theorem denominator_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ (l : ℕ) (P : Ideal (Zbar)), l.Prime ∧ (∀ n, l ^ 2 ∣ blockSize n x) ∧
      P.IsMaximal ∧ (l : Zbar) ∈ P ∧ DenominatorRanks x l P := by
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test pr
  exact ⟨l,P,pr,block_square test pr sub,place.1,place.2.1,denominator_ranks test out pr place⟩

/-- The witness orbit can be chosen separately for each obstruction prime. -/
theorem of_denominator_gap (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (gap : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n x) →
      ∃ (n : ℕ) (y : I), degree (piece C n y ∩ denominators x n y l) <
        finrank ℚ (orbitSpan n y) ∧ ¬ SplitsAbove (K n) (dimField (unitActors n y)) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨l,P,pr,sq,pm,mem,ranks⟩ := denominator_failure s fail
  obtain ⟨n,y,small,one⟩ := gap l pr sq
  have eq := (ranks n y).1 fun move => one (move.splits pm mem)
  unfold degree at small
  rw [eq] at small
  exact (lt_irrefl _) small

end CatLib.Frobenius.Tower.OrbitDegree
