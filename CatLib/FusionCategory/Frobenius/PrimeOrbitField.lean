/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DimensionField
public import CatLib.FusionCategory.Frobenius.DegreePairs

/-! # A common Galois test on full orbits of twice prime size -/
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
  {Q : Submodule ℤ ℂ} {l m : ℕ}

include hs in
theorem prime_two (h : FibonacciLoop a) (k : ReductionKernel s V Q)
    (test : Test V l) (out : x ∉ V) (prime : m.Prime)
    (size : (univ.filter (· ∈ piece C (n+1) x)).card = 2*m)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ finrank ℚ (orbitSpan (n+1) x)) :
    degree (unitActors (n+1) x) = 2 := by
  have num : degree (T (n+1)) = 2*m := by
    rw [← stage_eq p hs _ x,le_antisymm (span_le_piece _ _) full,size]
  have incl : unitActors (n+1) x ⊆ T (n+1) := fun _ h => h.1
  have dvd := IntermediateField.finrank_dvd_of_le_right (field_le incl)
  rw [field_degree (units_closed _ _),field_degree (closed_stage (B) _),num] at dvd
  obtain ⟨big,r,eq⟩ := even_degree p hs h full
  rw [eq,← two_mul] at dvd
  obtain ⟨u,v⟩ := bounds p hs k test out n
  rcases (Nat.dvd_prime prime).mp ((mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp dvd)
    with one|all <;> omega

include hs in
theorem fixed_iff (h : FibonacciLoop a)
    (two : degree (unitActors n x) = 2) (prime : m.Prime)
    (size : (univ.filter (· ∈ piece C n x)).card = 2*m)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : ∃ c ∈ T n, (σ^2) (d c) ≠ d c)
    (hb : b ∈ T n) : (σ^2) (d b) = d b ↔ b ∈ unitActors n x := by
  let H := dimField (unitActors n x)
  let K := dimField (T n)
  let E := K ⊓ fixedBy (σ^2)
  have deg : finrank ℚ H = 2 := (field_degree (units_closed _ _)).trans two
  have num : finrank ℚ K = 2*m := by
    rw [show K = dimField (T n) from rfl,field_degree (closed_stage (B) _),
      ← stage_eq p hs _ x,le_antisymm (span_le_piece _ _) full,size]
  let := FiniteDimensional.of_finrank_pos (show 0 < finrank ℚ H by omega)
  let := FiniteDimensional.of_finrank_pos (show 0 < finrank ℚ K by have := prime.pos; omega)
  obtain ⟨fix,ρ,other⟩ := fib_motion p hs h
  have ht : d a ∈ H := (field_mem (units_closed n x)).mpr (member (fib_inside h _ _))
  have le : H ≤ E := le_inf (field_le (fun _ h => h.1)) (two_fixed deg ht other (fix σ))
  have proper : ¬ K ≤ E := by
    intro sub
    obtain ⟨c,hc,mv⟩ := move
    have mem : d c ∈ K := (field_mem (closed_stage (B) n)).mpr (member hc)
    exact mv (sub mem).2
  have eq : E = H := no_middle prime deg num le inf_le_left proper
  have db : d b ∈ K := (field_mem (closed_stage (B) n)).mpr (member hb)
  rw [saturated p hs full hb,← field_mem (units_closed n x)]
  change (σ^2) (d b) = d b ↔ d b ∈ H
  rw [← eq]
  exact ⟨fun f => ⟨db,f⟩,fun g => g.2⟩

include hs in
theorem fixed_square (h : FibonacciLoop a)
    (two : degree (unitActors n x) = 2) (prime : m.Prime)
    (size : (univ.filter (· ∈ piece C n x)).card = 2*m)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : ∀ j : ℕ, ∃ c ∈ T n, (σ^(2^j : ℕ)) (d c) ≠ d c)
    (hb : b ∈ T n) (j : ℕ) : ((σ^2)^(2^j : ℕ)) (d b ^ 2) = d b ^ 2 ↔ b ∈ unitActors n x := by
  have step (i : ℕ) : (σ^(2^i : ℕ))^2 = (σ^2)^(2^i : ℕ) := by
    rw [← pow_mul,← pow_mul,mul_comm]
  have eq (i : ℕ) : ((σ^2)^(2^i : ℕ)) (d b) = d b ↔ b ∈ unitActors n x := by
    rw [← step]
    apply fixed_iff p hs h two prime size full _ _ hb
    rw [← pow_mul,← pow_succ]
    exact move _
  rw [map_pow]
  refine ⟨fun e => (eq (j+1)).mp ?_,fun t => congrArg (· ^ 2) ((eq j).mpr t)⟩
  rw [pow_succ (2 : ℕ) j,pow_mul,pow_two ((σ^2)^(2^j : ℕ)),AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with v|v
  · rw [v,v]
  rw [v,map_neg,v,neg_neg]

include hs in
theorem leaves_every_pair (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (outside : b ∉ unitActors n x) (hy : y ∈ piece C n x) :
    ∃ z, (B).Occurs b y z ∧ z ≠ y ∧ z ≠ h.mate y := by
  obtain ⟨z,occ,no⟩ := everywhere p hs full hb outside hy
  refine ⟨z,occ,fun e => no ?_,fun e => no ?_⟩
  · rw [e]
    exact self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels _) _
  rw [e]
  exact mate_orbit h n x y

include hs in
theorem stationary_iff (h : FibonacciLoop a)
    (two : degree (unitActors n x) = 2) (prime : m.Prime)
    (size : (univ.filter (· ∈ piece C n x)).card = 2*m)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (move : ∀ j : ℕ, ∃ c ∈ T n, (σ^(2^j : ℕ)) (d c) ≠ d c)
    (hb : b ∈ T n) (hy : y ∈ piece C n x) (j : ℕ) :
    ((σ^2)^(2^j : ℕ)) (d b ^ 2) = d b ^ 2 ↔
      ∀ z, (B).Occurs b y z → z = y ∨ z = h.mate y := by
  rw [fixed_square p hs h two prime size full σ move hb j]
  refine ⟨fun mem => within_pairs p hs h full two mem y hy,fun keep => ?_⟩
  by_contra out
  obtain ⟨z,occ,ne,diff⟩ := leaves_every_pair p hs h full hb out hy
  exact (keep z occ).elim ne diff

end OrbitDegree
end CatLib.Frobenius.Tower
