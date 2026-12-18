/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:53:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullSpanMinor

/-! # The dimension span of any orbit is determined by the acting subcategory

The action gives one inequality. The categorical projector gives the
reverse inequality, without a positivity assumption on the trace.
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

def space (U : Set I) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (fun i : ↥(univ.filter (· ∈ U)) => d i.val))

instance finiteSpace (U : Set I) : FiniteDimensional ℚ (space U) :=
  by unfold space; exact FiniteDimensional.span_of_finite ℚ (Set.finite_range _)

def degree (U : Set I) := finrank ℚ (space U)

theorem member (hi : y ∈ U) : d y ∈ space U :=
  Submodule.subset_span ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩

theorem compare {c : ℂ} (nc : c ≠ 0) (h : ∀ i ∈ U, c * d i ∈ space W) :
    degree U ≤ degree W := by
  let L : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun z => c⁻¹ * z
      map_add' := fun _ _ => mul_add ..
      map_smul' := fun _ _ => mul_smul_comm .. }
  have le : space U ≤ (space W).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,h i.val (mem_filter.mp i.property).2,inv_mul_cancel_left₀ nc _⟩
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)

theorem independent (full : (univ.filter (· ∈ U)).card ≤ degree U) :
    LinearIndependent ℚ (fun i : ↥(univ.filter (· ∈ U)) => d i.val) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  refine le_antisymm ?_ (finrank_range_le_card _)
  rw [Fintype.card_coe]
  exact full

theorem inherited (full : (univ.filter (· ∈ U)).card ≤ degree U) (sub : W ⊆ U) :
    (univ.filter (· ∈ W)).card = degree W := by
  let inc (j : ↥(univ.filter (· ∈ W))) : ↥(univ.filter (· ∈ U)) := ⟨j.val,mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp j.property).2⟩⟩
  have inj : Function.Injective inc := fun _ _ eq => Subtype.ext (congrArg (fun j : ↥(univ.filter (· ∈ U)) => j.val) eq)
  rw [← Fintype.card_coe]
  exact linearIndependent_iff_card_eq_finrank_span.mp ((independent full).comp inc inj)

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
include hs

theorem pivotal_mem (hi : y ∈ U) : δ y ∈ space U := by
  change pivotalDimension ℂ p y.rep ∈ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs y) with e|e
  · rw [e]; exact member hi
  rw [e]; exact (space U).neg_mem (member hi)

theorem compare_pivotal {c : ℂ} (nc : c ≠ 0) (h : ∀ i ∈ U, c * δ i ∈ space W) :
    degree U ≤ degree W := by
  apply compare nc
  intro i hi
  have t : c * pivotalDimension ℂ p i.rep ∈ space W := h i hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with e|e
  · rwa [e] at t
  rwa [e,mul_neg,Submodule.neg_mem_iff] at t

theorem orbit_eq (S : ClosedSimpleClasses ℂ C) (x : I) :
    degree (orbit (B) S.mem x) = degree {a | S.mem a} := by
  obtain ⟨c,nc,proj⟩ := PrimeOrbit.projector_factor p hs S x
  apply le_antisymm
  · refine compare_pivotal p hs nc (fun j hj => ?_)
    rw [← proj j hj,OrbitProjector.entry]
    apply Submodule.sum_mem
    intro a ha
    simpa only [Rat.smul_def,Rat.cast_natCast] using
      (space {a | S.mem a}).smul_mem (N a.rep x.rep j.rep : ℚ)
        (pivotal_mem p hs (y := a) (mem_filter.mp ha).2)
  have nz : δ x ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)
  refine compare_pivotal p hs nz (fun a ha => ?_)
  rw [mul_comm,← pivotalDimension_tensor,pivotalDimension_sum_simples]
  apply Submodule.sum_mem
  intro j _
  change (N a.rep x.rep j.rep : ℂ) * δ j ∈ space (orbit (B) S.mem x)
  by_cases ne : N a.rep x.rep j.rep = 0
  · rw [ne,Nat.cast_zero,zero_mul]; exact Submodule.zero_mem _
  have mem : j ∈ orbit (B) S.mem x :=
    ⟨a,ha,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr ne)⟩
  simpa only [Rat.smul_def,Rat.cast_natCast] using
    (space (orbit (B) S.mem x)).smul_mem (N a.rep x.rep j.rep : ℚ) (pivotal_mem p hs mem)

theorem stage_eq (n : ℕ) (x : I) :
    finrank ℚ (orbitSpan n x) = degree (T n) := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have eq : T n = {a | S.mem a} := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  change degree (orbit (B) (T n) x) = _
  rw [eq]
  exact orbit_eq p hs S x

theorem suborbit_eq (S : ClosedSimpleClasses ℂ C) (sub : {a | S.mem a} ⊆ T n)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hy : y ∈ piece C n x) :
    (univ.filter (· ∈ orbit (B) S.mem y)).card = degree {a | S.mem a} := by
  rw [← orbit_eq p hs S y]
  apply inherited (U := piece C n x) full
  rintro j ⟨a,ha,e⟩
  exact trans (B) (closed_stage (B) n) hy ⟨a,sub ha,e⟩

theorem bound {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (h : ∀ i ∈ U, δ i ∈ Submodule.span ℚ (Set.range v)) :
    degree U ≤ Fintype.card ι := by
  have le : space U ≤ Submodule.span ℚ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have t : pivotalDimension ℂ p i.val.rep ∈ Submodule.span ℚ (Set.range v) :=
      h i.val (mem_filter.mp i.property).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i.val) with e|e
    · rwa [e] at t
    rwa [e,Submodule.neg_mem_iff] at t
  let := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  exact (Submodule.finrank_mono le).trans (finrank_range_le_card v)

end OrbitDegree
end CatLib.Frobenius.Tower
