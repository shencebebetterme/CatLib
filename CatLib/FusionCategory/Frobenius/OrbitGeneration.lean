/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:34:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MinimalObstruction

/-! # Generating a category from the survivors of a single orbit

In a minimal obstruction with nontrivial universal grading, every positive
stage lies in the surviving set. Within a stage orbit, each label is a
constituent of a triple product of survivors, with the middle factor
dualized. At a refinement the last two factors can even be chosen in
a prescribed sibling orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower LocalChain Finset
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "γ" => fusionUniversalGrading ℂ C

namespace MinimalObstruction
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  {p : PivotalStructure C} {hs : p.IsSpherical} {V : Set (SimpleClass C)} {l : ℕ}
  (h : MinimalObstruction p hs V l)
include h

/-- Prescribe the last factor in the triple. -/
theorem triple (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {w z : I} (zw : z ∈ piece C (n+1) w) :
    ∃ u ∈ piece C (n+1) w ∩ V, ∃ v ∈ piece C (n+1) w ∩ V,
      ∃ a, (B).Occurs u ((B).dual v) a ∧ (B).Occurs a w z := by
  obtain ⟨a,ha,az⟩ := zw
  obtain ⟨v,hv,sv,u,hu,su,uv⟩ := h.covers nt ha w
  exact ⟨u,⟨hu,su⟩,v,⟨hv,sv⟩,a,((B).occurs_right_dual ..).mp uv,az⟩

theorem sibling_triple (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {w z : I} (zw : z ∈ piece C (n+1) w) :
    ∃ u ∈ piece C (n+2) z ∩ V, ∃ v ∈ piece C (n+2) w ∩ V,
      ∃ a, (B).Occurs u ((B).dual v) a ∧ (B).Occurs a w z := by
  obtain ⟨a,ha,az⟩ := zw
  obtain ⟨v,hv,sv,u,hu,su,uv⟩ := h.toJointObstruction.between ha (h.neutral nt ha) az
  exact ⟨u,⟨hu,su⟩,v,⟨hv,sv⟩,a,((B).occurs_right_dual ..).mp uv,az⟩

/-- An entire orbit is in the tensor closure of its own survivors. -/
theorem orbit_generated (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    (n : ℕ) (x : I) {S : Set I} (keep : piece C (n+1) x ∩ V ⊆ S) :
    piece C (n+1) x ⊆ (B).Generated S := by
  obtain ⟨w,hw,sw,_⟩ := h.prime.meets n x
  have eq := (piece_eq_iff _ _ _).mpr hw
  intro z hz
  obtain ⟨u,hu,v,hv,a,uv,az⟩ := h.triple nt (n := n) (w := w) (z := z) (eq.symm ▸ hz)
  rw [eq] at hu hv
  exact .mul (.mul (.of_mem (keep hu)) (.dual (.of_mem (keep hv))) uv)
    (.of_mem (keep ⟨hw,sw⟩)) az

theorem survivors_generate (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    (n : ℕ) {x : I} (out : x ∉ V) {S : Set I} (keep : piece C (n+1) x ∩ V ⊆ S) :
    TensorGenerates S := by
  have gen := (isTensorGenerator_iff_singleton ℂ _).mp (h.generators x out)
  rw [SimpleClass.of_rep,tensorGenerates_iff_generated ℂ] at gen
  have closed : (B).IsClosedSupport ((B).Generated S) :=
    ⟨fun e => .unit e,fun e => .dual e,fun r t e => .mul r t e⟩
  have incl : ({x} : Set I) ⊆ (B).Generated S :=
    Set.singleton_subset_iff.mpr (h.orbit_generated nt n x keep ((piece_eq_iff _ _ _).mp rfl))
  exact (tensorGenerates_iff_generated ℂ _).mpr fun i =>
    (B).generated_subset closed incl (gen i)

theorem pair_generator (nt : Nat.card (fusionUniversalGradingGroup ℂ C) ≠ 1)
    {n : ℕ} {x y : I} (out : x ∉ V) (pair : piece C (n+1) x = {x,y}) :
    IsTensorGenerator y.rep := by
  rw [isTensorGenerator_iff_singleton ℂ,SimpleClass.of_rep]
  apply h.survivors_generate nt n out
  rw [pair]
  rintro i ⟨hi,vi⟩
  exact (show i = x ∨ i = y from hi).resolve_left (fun e => out (e ▸ vi))

end MinimalObstruction
end CatLib.Frobenius
