/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:49:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteCharacter

/-! # The surviving simples generate every fusion subcategory locally

On an orbit with no surviving squares the full diagonal trace is zero.
The subcategory part is nonzero, so a surviving simple outside the
subcategory must fix some label of that orbit with nonzero multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C


local notation "N" => fusionMultiplicity ℂ

namespace FiniteCharacter
variable {R : Type} [CommRing R] {w : SimpleClass C → R} (h : FiniteCharacter w)
include h

theorem full_diagonal (i : I) :
    ∑ a, (N a.rep i.rep i.rep : R) * w a = w i ^ 2 := by
  have eq := h.mul i (fusionDualClass ℂ i)
  rw [h.dual,← sq] at eq
  simp_rw [OrbitProjector.reciprocity] at eq
  exact eq.symm

/-- The multiplicity itself must act nontrivially on the surviving value. -/
theorem escape (S : ClosedSimpleClasses ℂ C) (x : I)
    (lost : ∀ i ∈ orbit (B) S.mem x, w i ^ 2 = 0) :
    ∃ i ∈ orbit (B) S.mem x, ∃ a, ¬ S.mem a ∧
      (N a.rep i.rep i.rep : R) * w a ≠ 0 := by
  by_contra! no
  apply h.subcategories S
  rw [← h.orbitTrace S x]
  apply sum_eq_zero
  intro i hi
  have mem := (mem_filter.mp hi).2
  rw [← lost i mem,← h.full_diagonal]
  apply sum_subset (subset_univ _)
  intro a _ ha
  exact no i mem a (fun e => ha (mem_filter.mpr ⟨mem_univ _,e⟩))

/-- If a closed set T extends S properly, there is a surviving label
in the difference. Otherwise the orbit of x would force such a witness. -/
theorem extends_support (S : ClosedSimpleClasses ℂ C) {T : Set I}
    (cl : (B).IsClosedSupport T) (sub : {i | S.mem i} ⊆ T)
    {x : I} (hx : x ∈ T) (miss : ¬ S.mem x) :
    ∃ a ∈ T, ¬ S.mem a ∧ w a ≠ 0 := by
  by_contra! no
  have within (i : I) (hi : i ∈ orbit (B) S.mem x) : i ∈ T ∧ ¬ S.mem i := by
    obtain ⟨a,ha,e⟩ := hi
    exact ⟨cl.mul (sub ha) hx e,fun hsi =>
      miss ((closed_labels S).mul ((closed_labels S).dual ha) hsi
        (((B).occurs_left_dual ..).mp e))⟩
  obtain ⟨i,hi,a,ha,act⟩ := h.escape S x (fun i hi => by
    obtain ⟨it,is'⟩ := within i hi
    rw [no i it is',sq,zero_mul])
  have occ : (B).Occurs a i i :=
    (Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr fun e => left_ne_zero_of_mul act (by rw [e,Nat.cast_zero]))
  have it := (within i hi).1
  exact right_ne_zero_of_mul act (no a (cl.mul it (cl.dual it) (((B).occurs_right_dual ..).mp occ)) ha)

/-- The support inside T generates T, without a minimality or grading condition. -/
theorem generates {T : Set I} (cl : (B).IsClosedSupport T) :
    (B).Generated (T ∩ {i | w i ≠ 0}) = T := by
  let U := T ∩ {i | w i ≠ 0}
  let S : ClosedSimpleClasses ℂ C := {
    mem := (B).Generated U
    unit := .unit (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)
    dual := fun _ hi => .dual hi
    mul := fun _ _ _ ha hb e => .mul ha hb ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr e)) }
  have sub : {i | S.mem i} ⊆ T := (B).generated_subset cl Set.inter_subset_left
  refine Set.Subset.antisymm sub fun x hx => ?_
  by_contra miss
  obtain ⟨a,ha,out,nz⟩ := h.extends_support S cl sub hx miss
  exact out (.of_mem ⟨ha,nz⟩)

theorem tensor_generates : TensorGenerates {i | w i ≠ 0} := by
  have all : (B).IsClosedSupport Set.univ := ⟨fun _ => trivial,fun _ => trivial,fun _ _ _ => trivial⟩
  have eq := h.generates all
  rw [Set.univ_inter] at eq
  rw [tensorGenerates_iff_generated ℂ,eq]
  exact fun _ => trivial

end FiniteCharacter
end CatLib.Frobenius.Tower
