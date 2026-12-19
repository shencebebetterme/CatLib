/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:47:13 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TransparentQuotient
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.FusionCategory.Grading.TambaraYamagamiFermion
public import CatLib.FusionCategory.NearIntegral.Braiding
public import CatLib.Modular.PositiveInvertible

/-! # The transparent subgroup of braided Tambara–Yamagami categories -/

@[expose] public section
noncomputable section
namespace CatLib.HasTambaraYamagamiRules
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open FusionCenter ClosedSimpleClasses
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer
set_option backward.isDefEq.respectTransparency false

include h
theorem near_integral : ∃ i : L, ¬ IsTensorInvertible i.rep ∧ IsNearIntegralAt ℂ i := by
  obtain ⟨i,hi⟩ : ∃ i : L, ¬ IsTensorInvertible i.rep := by
    by_contra! all
    exact h.nonpointed fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
  refine ⟨i,hi,invertibles ℂ C,fun j => ?_⟩
  change IsTensorInvertible j.rep ↔ j ≠ i
  refine ⟨fun a e => hi (e ▸ a),fun ne => ?_⟩
  by_contra nj
  have e := SimpleClass.of_eq_iff.mpr (h.unique j.rep i.rep inferInstance inferInstance nj hi)
  exact ne (by simpa only [SimpleClass.of_rep] using e)

variable [Fintype (SimpleClass C)] (ns : ¬ ∀ X Y : C, Centralizes X Y)
include ns

theorem tannakian_center :
    letI := (Z).fusionCategory
    letI := (Z).symmetryOfTransparent le_rfl
    IsTannakian ℂ (Z).Category := by
  obtain ⟨i,ni,m⟩ := h.near_integral
  let := (Z).fusionCategory
  let := (Z).symmetryOfTransparent le_rfl
  have st : (Z) ≤ leftStabilizer ℂ i.rep := by
    apply (property_le_iff ..).mp
    rw [← h.adjoint_eq_stabilizer ℂ ni,h.adjoint_eq_pointed ℂ,← invertibles_property ℂ C]
    apply (property_le_iff ..).mpr
    intro j hj
    change IsTensorInvertible j.rep
    by_contra nj
    have v := SimpleClass.of_eq_iff.mpr (h.unique j.rep i.rep inferInstance inferInstance nj ni)
    have e : j = i := by simpa only [SimpleClass.of_rep] using v
    subst j
    have t := ((Z).simple_rep i).mpr hj
    rw [centralizer,centralizerClasses_property,property_top] at t
    exact ns (m.exceptional_transparent_iff.mp t)
  exact ((Z).positive_of_stabilizer le_rfl i st).isTannakian

/-- Intrinsic form of χ(g,g) = 1. No coordinates or normalized
choice of braiding on mixed tensor products is needed. -/
theorem transparent_iff_self_braiding (j : L) :
    (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _ := by
  obtain ⟨i,ni,m⟩ := h.near_integral
  by_cases e : j = i
  · subst j
    simp only [ni,false_and,iff_false]
    exact fun t => ns (m.exceptional_transparent_iff.mp (fun Y _ => t Y))
  have inv : IsTensorInvertible j.rep := by
    by_contra nj
    have v := SimpleClass.of_eq_iff.mpr (h.unique j.rep i.rep inferInstance inferInstance nj ni)
    exact e (by simpa only [SimpleClass.of_rep] using v)
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.weaklyIntegral ℂ))
  have eq := pos.self_braiding_eq_twist j (fusionFPDim_rep_of_invertible ℂ j inv)
  have t : (∀ Y, Centralizes j.rep Y) ↔ twistScalar ℂ r j = 1 :=
    (show (∀ Y, Centralizes j.rep Y) ↔ braidedCentralizer ⊤ j.rep from
      ⟨fun c Y _ => c Y,fun c Y => c Y trivial⟩).trans (m.transparent_iff_twist r e)
  rw [t,eq,and_iff_right inv]
  let := inv.isEquivalence_tensorLeft
  let : Simple (j.rep ⊗ j.rep) := simple_obj (tensorLeft j.rep) j.rep
  exact ⟨fun a => by rw [a,one_smul],fun a => smul_left_injective ℂ
    (id_nonzero (j.rep ⊗ j.rep)) (a.trans (one_smul ℂ _).symm)⟩

end CatLib.HasTambaraYamagamiRules
