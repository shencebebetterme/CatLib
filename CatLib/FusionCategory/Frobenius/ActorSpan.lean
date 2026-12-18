/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:05:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnitStage

/-! # Recognizing the action on subcategory orbits from the dimension alone

On an orbit with independent dimensions, an actor preserving the smaller
orbit of even one input preserves the smaller orbit of every input.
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

open BalancedCover
variable (S : ClosedSimpleClasses ℂ C)

theorem image_mem (h : ∀ j, (B).Occurs a y j → j ∈ W) : d a * d y ∈ space W := by
  rw [← (signed_weights C).row]
  apply Submodule.sum_mem
  intro j _
  by_cases nz : (signedCoefficient C a y j : ℂ) = 0
  · rw [nz,zero_mul]; exact Submodule.zero_mem _
  simpa only [Rat.smul_def,Rat.cast_intCast] using
    (space W).smul_mem (signedCoefficient C a y j : ℚ)
      (member (h j ((signed_weights C).support a y j nz)))

theorem translate (y : I) {c : ℂ} (hc : c ∈ space {i | S.mem i}) :
    c * d y ∈ space (orbit (B) S.mem y) := by
  unfold space at hc
  induction hc using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨i,rfl⟩ := hv
    exact image_mem (fun _ occ => ⟨_,(mem_filter.mp i.property).2,occ⟩)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

include hs in
theorem translate_iff (y : I) (c : ℂ) :
    c * d y ∈ space (orbit (B) S.mem y) ↔ c ∈ space {i | S.mem i} := by
  let L : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun z => z / d y
      map_add' := fun _ _ => add_div ..
      map_smul' := fun _ _ => smul_div_assoc .. }
  let W := space (orbit (B) S.mem y)
  have nz := (signed_weights C).nonzero y
  have le : space {i | S.mem i} ≤ W.map L :=
    fun z hz => ⟨_,translate S y hz,mul_div_cancel_right₀ z nz⟩
  have eq := Submodule.eq_of_le_of_finrank_le le
    ((Submodule.finrank_map_le L W).trans_eq (orbit_eq p hs S y))
  refine ⟨fun mem => ?_,translate S y⟩
  rw [eq]
  exact ⟨_,mem,mul_div_cancel_right₀ _ nz⟩

theorem excluded (full : (univ.filter (· ∈ U)).card ≤ degree U) (hz : z ∈ U) :
    d z ∉ space (U \ {z}) := by
  have bad := (independent full).notMem_span ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  intro mem
  apply bad
  refine Submodule.span_mono ?_ mem
  rintro _ ⟨i,rfl⟩
  have get (A : Set I) (j : ↥(univ.filter (· ∈ A))) : j.val ∈ A :=
    (mem_filter.mp j.property).2
  obtain ⟨hi,ne⟩ := get (U \ {z}) i
  exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,fun eq => ne (congrArg Subtype.val eq),rfl⟩

include hs in
theorem no_escape (full : (univ.filter (· ∈ U)).card ≤ degree U)
    (all : ∀ j, (B).Occurs a y j → j ∈ U)
    (sub : W ⊆ U) (mem : d a * d y ∈ space W) (occ : (B).Occurs a y z) : z ∈ W := by
  by_contra out
  let R := space (U \ {z})
  have le : space W ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi := (mem_filter.mp i.property).2
    exact member (U := U \ {z}) ⟨sub hi,fun eq => out ((show i.val = z from eq) ▸ hi)⟩
  have m : pivotalDimension ℂ p a.rep * pivotalDimension ℂ p y.rep ∈ R := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs a) with e|e <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs y) with f|f <;>
      simpa only [e,f,mul_neg,neg_mul,Submodule.neg_mem_iff] using le mem
  rw [← pivotalDimension_tensor,pivotalDimension_sum_simples] at m
  change ∑ j : I, (N a.rep y.rep j.rep : ℂ) * δ j ∈ R at m
  rw [← add_sum_erase _ _ (mem_univ z)] at m
  have rest : ∑ j ∈ univ.erase z, (N a.rep y.rep j.rep : ℂ) * δ j ∈ R := by
    apply Submodule.sum_mem
    intro j hj
    by_cases e : N a.rep y.rep j.rep = 0
    · rw [e,Nat.cast_zero,zero_mul]; exact R.zero_mem
    have h : j ∈ U := all j ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr e))
    have t : δ j ∈ R := pivotal_mem p hs (U := U \ {z}) (y := j) ⟨h,(mem_erase.mp hj).1⟩
    simpa only [Rat.smul_def,Rat.cast_natCast] using R.smul_mem (N a.rep y.rep j.rep : ℚ) t
  have val := (R.add_mem_iff_left rest).mp m
  have ne : (N a.rep y.rep z.rep : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ))
  have t : δ z ∈ R := by
    have v : (N a.rep y.rep z.rep : ℚ) • δ z ∈ R := by
      simpa only [Rat.smul_def,Rat.cast_natCast] using val
    simpa only [inv_smul_smul₀ ne] using R.smul_mem (N a.rep y.rep z.rep : ℚ)⁻¹ v
  apply excluded full (all z occ)
  change pivotalDimension ℂ p z.rep ∈ R at t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs z) with e|e
  · rwa [e] at t
  rwa [e,Submodule.neg_mem_iff] at t

include hs in
theorem preserves_iff (sub : {i | S.mem i} ⊆ T n)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (ha : a ∈ T n) (hy : y ∈ piece C n x) :
    (∀ z, (B).Occurs a y z → z ∈ orbit (B) S.mem y) ↔ d a ∈ space {i | S.mem i} := by
  rw [← translate_iff p hs S y]
  refine ⟨image_mem,fun mem z occ => ?_⟩
  refine no_escape p hs (U := piece C n x) full
    (fun _ e => trans (B) (closed_stage (B) n) hy ⟨a,ha,e⟩) ?_ mem occ
  rintro _ ⟨b,hb,e⟩
  exact trans (B) (closed_stage (B) n) hy ⟨b,sub hb,e⟩

include hs in
theorem saturated (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (ha : a ∈ T n) :
    a ∈ unitActors n x ↔ d a ∈ space (unitActors n x) := by
  refine ⟨member,fun h => ⟨ha,fun i hi j occ => ?_⟩⟩
  have mem : d a ∈ space {b | (unitStage n x).mem b} := by
    rwa [show {b | (unitStage n x).mem b} = unitActors n x from Set.ext fun _ => unitStage_iff]
  exact (inside hi ((preserves_iff p hs _ (unitStage_sub n x) full ha hi).mpr mem j occ)).2

include hs in
theorem everywhere (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (ha : a ∈ T n) (out : a ∉ unitActors n x) (hy : y ∈ piece C n x) :
    ∃ z, (B).Occurs a y z ∧ z ∉ orbit (B) (unitStage n x).mem y := by
  by_contra! no
  apply out
  rw [saturated p hs full ha,show unitActors n x = {b | (unitStage n x).mem b} from
    Set.ext fun _ => unitStage_iff.symm]
  exact (preserves_iff p hs _ (unitStage_sub n x) full ha hy).mp no

end OrbitDegree
end CatLib.Frobenius.Tower
