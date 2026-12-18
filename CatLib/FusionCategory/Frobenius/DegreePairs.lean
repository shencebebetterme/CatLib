/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:04:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicOrbit
public import CatLib.FusionCategory.Frobenius.PairedMinors

/-! # Unit-ratio actors on a six-label obstruction -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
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
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ

open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l : ℕ}

include hs in
theorem suborbit_card (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hy : y ∈ piece C n x) :
    (univ.filter (· ∈ orbit (B) (unitStage n x).mem y)).card = degree (unitActors n x) := by
  rw [suborbit_eq p hs _ (unitStage_sub n x) full hy]
  exact congrArg degree (Set.ext fun _ => unitStage_iff)

theorem mate_orbit (h : FibonacciLoop a) (n : ℕ) (x y : I) :
    h.mate y ∈ orbit (B) (unitStage n x).mem y :=
  ⟨a,unitStage_iff.mpr (fib_inside h n x),(Perron.occurs ..).mpr
    (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp ((h.edge y).trans_ne one_ne_zero)))⟩

theorem pair_subset (h : FibonacciLoop a) (n : ℕ) (x y : I) :
    ({y,h.mate y} : Finset I) ⊆ univ.filter (· ∈ orbit (B) (unitStage n x).mem y) := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hj with rfl|same
  · exact self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels _) _
  rw [mem_singleton.mp same]
  exact mate_orbit h n x y

include hs in
theorem even_degree (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x)) :
    2 ≤ degree (unitActors n x) ∧ Even (degree (unitActors n x)) := by
  rw [← suborbit_card p hs full ((piece_eq_iff n x x).mp rfl)]
  constructor
  · simpa [(h.ne x).symm] using card_le_card (pair_subset h n x x)
  apply h.even
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,trans (B) (closed_labels _) (mem_filter.mp hi).2
    (mate_orbit h n x i)⟩

include hs in
theorem degree_two (h : FibonacciLoop a) (k : ReductionKernel s V Q)
    (test : Test V l) (out : x ∉ V)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6)
    (span : 6 ≤ finrank ℚ (orbitSpan (n+1) x)) :
    degree (unitActors (n+1) x) = 2 := by
  obtain ⟨lo,hi⟩ := bounds p hs k test out n
  obtain ⟨big,r,hr⟩ := even_degree p hs h (six.trans_le span)
  omega

def WithinPairs (h : FibonacciLoop a) (n : ℕ) (x b : I) :=
  ∀ y ∈ piece C n x, ∀ z, (B).Occurs b y z → z = y ∨ z = h.mate y

include hs in
theorem within_pairs (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (two : degree (unitActors n x) = 2)
    (hb : b ∈ unitActors n x) : WithinPairs h n x b := by
  intro i hi j occ
  have eq := eq_of_subset_of_card_le (pair_subset h n x i)
    (by rw [suborbit_card p hs full hi,two]; simp [(h.ne i).symm])
  have mem : j ∈ univ.filter (· ∈ orbit (B) (unitStage n x).mem i) :=
    mem_filter.mpr ⟨mem_univ _,b,unitStage_iff.mpr hb,occ⟩
  simpa [← eq] using mem

include hs in
theorem of_small_cross (h : FibonacciLoop a)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6)
    (span : 6 ≤ finrank ℚ (orbitSpan (n+1) x))
    (hb : (B).Generated (smallActors (n+1)) b) (cross : ¬ WithinPairs h (n+1) x b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,Q,hw,_,hx,k⟩ := Residue.common_kernel p hs s x fail
  obtain ⟨q,test⟩ := common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun hit => hit hx
  have full := six.trans_le span
  exact cross (within_pairs p hs h full (degree_two p hs h k test out six span)
    ⟨(B).generated_subset (closed_stage (B) _) (fun _ h => h.1) hb,
      extend (fun _ h => h.1) (fun _ h => (small_sub p hs full h).2) hb⟩)

end OrbitDegree
end CatLib.Frobenius.Tower
