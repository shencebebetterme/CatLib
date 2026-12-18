/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:00:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeRatios
public import CatLib.FusionCategory.Frobenius.CommonSupport
public import CatLib.FusionCategory.Frobenius.SurvivorRank

/-! # The subcategory preserving algebraic-unit ratios on a stage orbit

Every actor in this subcategory preserves both sides of a reduction
kernel. The orbit projector bounds its dimension span by each side.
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
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)

def unitActors (n : ℕ) (x : I) : Set I := {a | a ∈ T n ∧ Safe (piece C n x) a}

def unitStage (n : ℕ) (x : I) := ClosedSimpleClasses.generated ℂ (unitActors n x)

theorem unitStage_iff : (unitStage n x).mem a ↔ a ∈ unitActors n x := by
  have sub : unitActors n x ⊆ T n := fun _ h => h.1
  exact ⟨fun h => ⟨(B).generated_subset (closed_stage (B) n) sub h,
    extend sub (fun _ h => h.2) h⟩,fun h => BasedRingData.Generated.of_mem h⟩

theorem unitStage_sub (n : ℕ) (x : I) : {a | (unitStage n x).mem a} ⊆ T n :=
  fun _ ha => (unitStage_iff.mp ha).1

theorem inside (hy : y ∈ piece C n x) (hz : z ∈ orbit (B) (unitStage n x).mem y) :
    z ∈ piece C n x ∧ IsIntegral ℤ (d z / d y) ∧ IsIntegral ℤ (d y / d z) := by
  obtain ⟨a,ha,occ⟩ := hz
  obtain ⟨mem,ok⟩ := unitStage_iff.mp ha
  exact ⟨trans (B) (closed_stage (B) n) hy ⟨a,mem,occ⟩,ok y hy z occ⟩

def smallActors (n : ℕ) : Set I := {a | a ∈ T n ∧ (Quadratic C a ∨
  ∃ S : ClosedSimpleClasses ℂ C, S.mem a ∧ {i | S.mem i} ⊆ T n ∧ (univ.filter S.mem).card = 3)}

include hs in
theorem small_sub (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x)) :
    smallActors (C := C) n ⊆ unitActors n x := by
  rintro a ⟨ha,h|⟨S,mem,sub,rank⟩⟩
  · refine ⟨ha,fun i _ j e => ⟨ratio C i j (quadratic_reachable C h e),?_⟩⟩
    apply ratio C j i
    apply quadratic_reachable C h
    have dual : (B).dual a = a := h.2.1
    simpa only [dual] using ((B).occurs_left_dual a i j).mp e
  exact ⟨ha,three_safe p hs S rank sub full mem⟩

include hs in
theorem of_small_generators (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (gen : T n ⊆ (B).Generated (smallActors n)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ (s x)) :=
  quotient s (fun _ h => h.1) gen (fun _ h => (small_sub p hs full h).2)

theorem degree_le (U : Set I) : degree U ≤ (univ.filter (· ∈ U)).card := by
  rw [← Fintype.card_coe]
  exact finrank_range_le_card (R := ℚ) (fun i : ↥(univ.filter (· ∈ U)) => d i.val)

variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l : ℕ}

theorem support (k : ReductionKernel s V Q) (hy : y ∈ piece C n x)
    (hz : z ∈ orbit (B) (unitStage n x).mem y) : z ∈ V ↔ y ∈ V := by
  have r := (inside hy hz).2
  exact ⟨fun hit => Classical.byContradiction fun out => k.separates y out hit r.1,
    fun hit => Classical.byContradiction fun out => k.separates z out hit r.2⟩

include hs in
theorem bounds (k : ReductionKernel s V Q) (test : PrimeOrbit.Test V l) (out : x ∉ V) (n : ℕ) :
    degree (unitActors (n+1) x) ≤ (PrimeOrbit.survivors V n x).card ∧
    (PrimeOrbit.survivors V n x).card + degree (unitActors (n+1) x) ≤
      (univ.filter (· ∈ piece C (n+1) x)).card := by
  let S := unitStage (n+1) x
  have eq : unitActors (n+1) x = {a | S.mem a} := Set.ext fun _ => unitStage_iff.symm
  have le (j : I) : degree (unitActors (n+1) x) ≤ (univ.filter (· ∈ orbit (B) S.mem j)).card := by
    rw [eq,← orbit_eq p hs S j]
    exact degree_le _
  obtain ⟨y,hy,hit,_⟩ := test.meets n x
  constructor
  · refine (le y).trans (card_le_card ?_)
    intro j hj
    have mem := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(inside hy mem).1,(support k hy mem).mpr hit⟩
  have hx := (piece_eq_iff (C := C) (n+1) x x).mp rfl
  have dis : Disjoint (PrimeOrbit.survivors V n x) (univ.filter (· ∈ orbit (B) S.mem x)) := by
    apply disjoint_left.mpr
    intro j hj mem
    exact out ((support k hx (mem_filter.mp mem).2).mp (mem_filter.mp hj).2.2)
  refine (Nat.add_le_add_left (le x) _).trans ?_
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with h|h
  · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  exact mem_filter.mpr ⟨mem_univ _,(inside hx (mem_filter.mp h).2).1⟩

end OrbitDegree
end CatLib.Frobenius.Tower
