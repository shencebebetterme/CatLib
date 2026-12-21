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
public import CatLib.FusionCategory.Symmetric.DeligneGeneral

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
section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses k C).centralizer
set_option backward.isDefEq.respectTransparency false

include h
theorem near_integral_over : ∃ i : L, ¬ IsTensorInvertible i.rep ∧ IsNearIntegralAt k i := by
  obtain ⟨i,hi⟩ : ∃ i : L, ¬ IsTensorInvertible i.rep := by
    by_contra! all
    exact h.nonpointed fun X _ => (all (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X)
  refine ⟨i,hi,invertibles k C,fun j => ?_⟩
  change IsTensorInvertible j.rep ↔ j ≠ i
  refine ⟨fun a e => hi (e ▸ a),fun ne => ?_⟩
  by_contra nj
  have e := SimpleClass.of_eq_iff.mpr (h.unique j.rep i.rep inferInstance inferInstance nj hi)
  exact ne (by simpa only [SimpleClass.of_rep] using e)

variable [Fintype (SimpleClass C)] (ns : ¬ ∀ X Y : C, Centralizes X Y)
include ns

theorem tannakian_center_over [CharZero k] :
    letI := (Z).fusionCategory
    letI := (Z).symmetryOfTransparent le_rfl
    IsTannakian k (Z).Category := by
  obtain ⟨i,ni,m⟩ := h.near_integral_over k
  let := (Z).fusionCategory
  let := (Z).symmetryOfTransparent le_rfl
  have st : (Z) ≤ leftStabilizer k i.rep := by
    apply (property_le_iff ..).mp
    rw [← h.adjoint_eq_stabilizer k ni,h.adjoint_eq_pointed k,← invertibles_property k C]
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
theorem transparent_of_ribbon (r : RibbonStructure C)
    (one : ∀ i : L, IsTensorInvertible i.rep → ribbonTrace k r i.rep (𝟙 _) = 1) (j : L) :
    (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _ := by
  obtain ⟨i,ni,m⟩ := h.near_integral_over k
  by_cases e : j = i
  · subst j
    simp only [ni,false_and,iff_false]
    exact fun t => ns (m.exceptional_transparent_iff.mp (fun Y _ => t Y))
  have inv : IsTensorInvertible j.rep := by
    by_contra nj
    have v := SimpleClass.of_eq_iff.mpr (h.unique j.rep i.rep inferInstance inferInstance nj ni)
    exact e (by simpa only [SimpleClass.of_rep] using v)
  have eq := RibbonStructure.self_braiding_of_dimension_one k r j inv (one j inv)
  have t : (∀ Y, Centralizes j.rep Y) ↔ twistScalar k r j = 1 :=
    (show (∀ Y, Centralizes j.rep Y) ↔ braidedCentralizer ⊤ j.rep from
      ⟨fun c Y _ => c Y,fun c Y => c Y trivial⟩).trans (m.transparent_iff_twist r e)
  rw [t,eq,and_iff_right inv]
  let := inv.isEquivalence_tensorLeft
  let : Simple (j.rep ⊗ j.rep) := simple_obj (tensorLeft j.rep) j.rep
  exact ⟨fun a => by rw [a,one_smul],fun a => smul_left_injective k
    (id_nonzero (j.rep ⊗ j.rep)) (a.trans (one_smul k _).symm)⟩

end

theorem transparent_iff_self_braiding_over
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type 1}
    [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasTambaraYamagamiRules C) (ns : ¬ ∀ X Y : C, Centralizes X Y) (j : SimpleClass C) :
    (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _ := by
  obtain ⟨r,hr⟩ := (h.weaklyIntegral k).ribbon_integral_simples
  refine h.transparent_of_ribbon k ns r ?_ j
  intro i inv
  simpa only [Nat.cast_one] using hr i 1 (by rw [fusionFPDim_rep_of_invertible k i inv,Nat.cast_one])

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (h : HasTambaraYamagamiRules C)
local notation "L" => SimpleClass C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses ℂ C).centralizer
set_option backward.isDefEq.respectTransparency false

include h
theorem near_integral : ∃ i : L, ¬ IsTensorInvertible i.rep ∧ IsNearIntegralAt ℂ i := by
  exact h.near_integral_over ℂ

variable [Fintype (SimpleClass C)] (ns : ¬ ∀ X Y : C, Centralizes X Y)
include ns

theorem tannakian_center :
    letI := (Z).fusionCategory
    letI := (Z).symmetryOfTransparent le_rfl
    IsTannakian ℂ (Z).Category := by
  exact h.tannakian_center_over ℂ ns

/-- Intrinsic form of χ(g,g) = 1. No coordinates or normalized
choice of braiding on mixed tensor products is needed. -/
theorem transparent_iff_self_braiding (j : L) :
    (∀ Y, Centralizes j.rep Y) ↔ IsTensorInvertible j.rep ∧
      (β_ j.rep j.rep).hom = 𝟙 _ := by
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.weaklyIntegral ℂ))
  refine h.transparent_of_ribbon ℂ ns r ?_ j
  intro i inv
  rw [ribbonTrace_id_eq_ribbonSimpleDimension]
  exact (pos i).trans (by rw [fusionFPDim_rep_of_invertible ℂ i inv,Complex.ofReal_one])

end CatLib.HasTambaraYamagamiRules
