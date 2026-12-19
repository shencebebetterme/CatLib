/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:02:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumBranch
public import CatLib.FusionCategory.Frobenius.FusionPivotTest
public import CatLib.FusionCategory.Frobenius.UnitCrossing
public import CatLib.FusionCategory.Frobenius.OrbitRows

/-! # Simultaneous categorical and relative tests at all positive stages -/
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


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ


/-- A direct test on the restriction of vacuum units. Only products
from the integral side to the nonintegral side need to be inspected. -/
theorem of_sparse_vacua (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (short : (O (n+1) x).card < 2 * finrank ℚ (orbitSpan (n+1) x))
    (sparse : ∀ a, VacuumActor p (n+1) a → ∀ c ∈ ({a,(B).dual a} : Set I),
      ∀ i ∈ piece C (n+1) x, i ∉ bad C x → ∀ j ∈ bad C x, (B).Occurs c i j →
        (B).coeff c i j = 1 ∧ ∀ k ∈ bad C x, (B).Occurs c i k → k = j) :
    IsIntegral ℤ (D s / squaredNormOfIso ℂ (s x)) := by
  have out : x ∉ bad C x := fun no => no (by
    rw [div_self ((signed_weights C).nonzero x)]; exact isIntegral_one)
  obtain ⟨m,e⟩ := global_eq C s (n+1) x
  rw [e,norm_eq C s,mul_div_assoc]
  apply (isIntegral_natCast m).mul
  rw [weight,mass,sum_div]
  apply IsIntegral.sum
  intro y hy
  rw [← div_pow]
  apply IsIntegral.pow
  by_contra miss
  obtain ⟨a,ha,i,hi,good,j,_,bad',occ⟩ :=
    vacuum_edge p hs short out (mem_filter.mp hy).2 miss
  have alt : ∃ c ∈ ({a,(B).dual a} : Set I), (B).Occurs c i j := by
    rcases occ with h|h
    · exact ⟨a,Or.inl rfl,h⟩
    exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨c,hc,ij⟩ := alt
  obtain ⟨one,uniq⟩ := sparse a ha c hc i hi good j bad' ij
  exact no_crossing C x (crosses_of_one C good bad' one uniq)

theorem DenominatorRanks.vacuum (p : PivotalStructure C) (hs : p.IsSpherical)
    {P : Ideal (Zbar)} (ranks : DenominatorRanks x l P)
    (thin : space (piece C (n+1) y ∩ denominators x (n+1) y l) ≠ orbitSpan (n+1) y) :
    VacuumSplit p (n+1) y P := by
  apply vacuum_split p hs
  exact by_contra fun stay => thin ((ranks (n+1) y).1 stay)

def CentralTest (p : PivotalStructure C) (x : I) (V : Set I) (l : ℕ) : Prop :=
  (∀ n, l ^ 2 ∣ blockSize n x) ∧
  (∀ n y, y ∉ V → (O (n+1) y).card < 2 * finrank ℚ (orbitSpan (n+1) y) →
    Branch p (n+1) y V l) ∧
  ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
    PivotTest p V l P ∧
    (∀ y, y ∉ V → DenominatorRanks y l P ∧ FlagTest P p y V l) ∧
    (∀ n (H : IntermediateField ℚ ℂ), H ≤ K n → ¬ MovesOver (K n) H P →
      l ^ (finrank ℚ (K n) / finrank ℚ H * 2) ∣ blockSize n x ∧
      ∀ y, StableOn n y V H → space (piece C n y ∩ V) = orbitSpan n y ∧
        (y ∉ V → finrank ℚ (orbitSpan n y) + degree (unitActors n y) ≤ (O n y).card)) ∧
    (∀ n y, space (piece C (n+1) y ∩ V) ≠ orbitSpan (n+1) y →
      ∃ σ : A, stableField (n+1) y V ≤ fixedBy σ ∧
        contraction P (K (n+1)) ≠ P.comap (conjugateEmbedding (K (n+1)) σ) ∧
        31/10 < ‖(F) / σ (F)‖ ∧ CentralMotion p σ) ∧
    ∀ n y W, V ⊆ W → space (piece C (n+1) y ∩ W) ≠ orbitSpan (n+1) y →
      ∃ σ : A, stableField (n+1) y W ≤ fixedBy σ ∧
        contraction P (K (n+1)) ≠ P.comap (conjugateEmbedding (K (n+1)) σ) ∧ CentralMotion p σ

theorem central_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (t : PrimeOrbit.Test V l) (sub : V ⊆ bad C x) :
    CentralTest p x V l := by
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test t.prime
  have pm : P.IsMaximal := place.1
  refine ⟨block_square test t.prime sub,fun _ _ out => vacuum_branch p hs test t out,
    P,place.1,place.2.1,pivot_test p hs test t.prime place,
    fun _ out => ⟨denominator_ranks test out t.prime place,flag_test p hs test out t.prime place⟩,
    ?_,fun _ _ => large_at_place p hs test place,
    fun _ _ _ incl => detects_split p hs test place incl⟩
  intro n H le stay
  refine ⟨relative_block test place t.prime le stay sub,fun y stable => ?_⟩
  have eq := relative_span test place le stable stay
  exact ⟨eq,fun out => large_of_same_span test out eq⟩

end CatLib.Frobenius.Tower.OrbitDegree
