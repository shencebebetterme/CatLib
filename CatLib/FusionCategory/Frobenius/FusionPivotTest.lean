/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:33:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitFusionPivot
public import CatLib.FusionCategory.Frobenius.VacuumExclusion
public import CatLib.FusionCategory.Frobenius.RelativeTest

/-! # A tensor product test beyond the surviving span -/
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


theorem pivot_motion (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (place : AtPlace s b l P) {W R : Set I}
    (sub : V ⊆ W) (rows : FusionPivots n x W R l)
    (thin : space (piece C n x ∩ R) ≠ orbitSpan n x) :
    MovesOver (K n) (stableField n x R) P := by
  by_contra stay
  apply thin
  refine le_antisymm (space_subset Set.inter_subset_left) ?_
  exact pivot_span place (show stableField n x R ≤ K n from inf_le_left) stay
    (rows.pivots p hs test sub) _ (fun _ ht => ht.2)
    fun i hi hit => member (U := piece C n x ∩ R) ⟨hi,hit⟩

/-- The prime and depth may be chosen in either order. All row
computations use the ordinary fusion rules. -/
theorem of_fusion_pivots (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (exclude : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n x) →
      ∃ n R, FusionPivots n x (bad C x) R l ∧
        space (piece C n x ∩ R) ≠ orbitSpan n x ∧
        ¬ SplitsAbove (K n) (stableField n x R) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,_,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test pr
  obtain ⟨n,R,rows,thin,one⟩ := exclude l pr (block_square test pr sub)
  exact one ((pivot_motion p hs test place sub rows thin).splits place.1 place.2.1)

end CatLib.Frobenius.Tower.OrbitDegree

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

variable {P : Ideal (integralClosure ℤ ℂ)}

def VacuumSplit (p : PivotalStructure C) (n : ℕ) (x : I) (P : Ideal (Zbar)) : Prop :=
  ∃ σ : A, dimField (unitActors n x) ≤ fixedBy σ ∧
    contraction P (K n) ≠ P.comap (conjugateEmbedding (K n) σ) ∧
    31/10 < ‖(F) / σ (F)‖ ∧ CentralMotion p σ

theorem vacuum_split (p : PivotalStructure C) (hs : p.IsSpherical)
    (move : MovesOver (K (n+1)) (dimField (unitActors (n+1) x)) P) :
    VacuumSplit p (n+1) x P := by
  obtain ⟨σ,fix,ne⟩ := move
  have mv : ¬ K (n+1) ≤ fixedBy σ := by
    intro all
    apply ne
    have h : conjugateEmbedding (K (n+1)) σ = algebraicEmbedding (K (n+1)) := by
      apply RingHom.ext
      intro t
      exact Subtype.ext (all t.val.property)
    rw [h]
    rfl
  exact ⟨σ,fix,ne,gap_over_units p hs mv fix,central_motion p hs σ mv⟩

/-- Every obstruction passes these simultaneous tests at one prime. -/
def PivotTest (p : PivotalStructure C) (V : Set I) (l : ℕ) (P : Ideal (Zbar)) : Prop :=
  (∀ n x W R, V ⊆ W → FusionPivots n x W R l →
    space (piece C n x ∩ R) ≠ orbitSpan n x → MovesOver (K n) (stableField n x R) P) ∧
  (∀ n x, ¬ MovesOver (K n) ⊥ P →
    (univ.filter (· ∈ piece C n x ∩ V)).card ≤ finrank ℚ (orbitSpan n x) →
    ∀ a ∈ T n, ∀ i ∈ piece C n x, i ∉ V → ∀ y ∈ V,
      (l : ℤ) ∣ PrimeOrbit.product a i y) ∧
  ∀ n x, VacuumSplit p (n+1) x P ∨
    ∀ y ∈ piece C (n+1) x, y ∈ V →
      (univ.filter (· ∈ piece C (n+1) x ∩ V)).card <
        finrank ℚ (orbitSpan (n+1) x) + (univ.filter (· ∈ unitBlock (n+1) x y)).card →
      ∀ c ∈ tensorRows (n+1) x V, Vanishes P (unitPart (n+1) x y (orient p c))

theorem pivot_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (pr : l.Prime) (place : AtPlace s b l P) :
    PivotTest p V l P := by
  refine ⟨fun _ _ _ _ => pivot_motion p hs test place,
    fun _ _ stay tight _ ha _ hi out _ hit =>
      tight_fusion p hs test pr place stay tight ha hi out hit,?_⟩
  intro n x
  by_cases move : MovesOver (K (n+1)) (dimField (unitActors (n+1) x)) P
  · exact Or.inl (vacuum_split p hs move)
  exact Or.inr fun _ hy hit small _ mem => part_vanishes p hs test place move hy hit
    (tensor_killed p hs test mem) small

end CatLib.Frobenius.Tower.OrbitDegree
