/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:20:40 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperUnits
public import CatLib.Modular.Transitive.Classification
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.SuperWitt.Decomposition

/-! # Fusion subcategories of a transitive super-modular category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false

theorem Moves.subcategory (h : Moves r) (A : Sub) : Moves (A.restrictRibbon r) := by
  intro i
  obtain ⟨σ,w⟩ := h (A.simpleEquiv i).val
  refine ⟨σ,fun j => ?_⟩
  erw [factor_dim r A,factor_dim r A,A.restrictRibbon_sMatrix,w]

omit [Fintype (SimpleClass C)] in
theorem OddLine.transparent (B : OddLine C) (i : L) :
    i ∈ Z ↔ i = u ∨ i = B.f := by
  rw [← B.center]
  change braidedCentralizer (⊤ : Sub).property i.rep ↔ _
  rw [property_top]
  exact ⟨fun h X => h X trivial,fun h X _ => h X⟩

namespace SuperAction
variable (h : SuperAction r)
include h

theorem symmetric (A : Sub) (sym : A ≤ A.centralizer) : A ≤ Z := by
  have int : IsIntegralFusion (C := A.Category) ℂ := by
    let := A.inheritedSymmetry sym
    exact integral_of_symmetric_over ℂ
  intro i hi
  obtain ⟨j,hj⟩ := A.simpleEquiv.surjective ⟨i,hi⟩
  obtain ⟨z,hz⟩ := int j.rep
  let s := A.restrictRibbon r
  let p := s.toBraidingTwist.toPivotal
  have norm := norm_pivotalDimension_eq_of_weaklyIntegral p s.isSpherical (int.isWeaklyIntegral ℂ) j
  have real : conj (ribbonSimpleDimension s j) = ribbonSimpleDimension s j :=
    sphericalDimension_real p s.isSpherical _
  have eq : d i ^ 2 = ((z^2:ℤ) : ℂ) := by
    rw [← show (A.simpleEquiv j).val = i from congrArg Subtype.val hj,← factor_dim]
    change ribbonSimpleDimension s j ^ 2 = _
    rw [sq]
    nth_rw 2 [← real]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change ((‖pivotalDimension ℂ p j.rep‖ ^ 2 : ℝ) : ℂ) = _
    rw [norm,hz]
    push_cast
    rfl
  let B := OddLine.ofCenter h.slight.some
  exact (B.transparent i).mpr (h.move.integral_square B i eq)

theorem center_le (A : Sub) : A ⊓ A.centralizer ≤ Z :=
  h.symmetric _ (inf_le_right.trans (centralizer_antitone inf_le_left))

theorem split {A T : Sub} (le : A ≤ T) : T = A ⊔ (T ⊓ A.centralizer) := by
  have top : (A ⊓ A.centralizer).centralizer = ⊤ := top_unique ((le_centralizer_iff ..).mpr (h.center_le A))
  rw [← inf_sup_of_le A _ T le,A.sup_centralizer_eq_centralizer_inf,top,inf_top_eq]

theorem sub_modular {A : Sub} (n : ¬ Z ≤ A) : Action (A.restrictRibbon r) := by
  refine ⟨(A.restrictRibbon r).isModular_iff_isMugerNondegenerate.mpr ?_,h.move.subcategory A⟩
  rw [A.nondegenerate_iff_inf_centralizer]
  apply le_antisymm _ (trivial_le _)
  intro i hi
  let B := OddLine.ofCenter h.slight.some
  rcases (B.transparent i).mp (h.center_le A hi) with a|a
  · exact a
  subst i
  apply False.elim
  apply n
  intro j hj
  rcases (B.transparent j).mp hj with rfl|rfl
  · exact A.unit
  · exact hi.1

theorem sub_super {A : Sub} (a : Z ≤ A) : SuperAction (A.restrictRibbon r) := by
  let s := h.slight.some
  have base (X : SVec ℂ) : A.property (s.F.obj X) := by
    apply (property_le_iff ..).mpr a
    rw [centralizer,centralizerClasses_property]
    exact fun Y _ => (s.transparent _).mp (s.F.obj_mem_essImage X) Y
  refine ⟨⟨{
      toLinearBraidedEmbedding := s.toLinearBraidedEmbedding.restrict A.property base
      transparent := ?_ }⟩,h.move.subcategory A⟩
  intro W
  rw [LinearBraidedEmbedding.restrict_essImage]
  constructor
  · intro hw U
    exact (centralizes_map_iff A.property.ι W U).mp ((s.transparent _).mp hw U.obj)
  intro hw
  have mem : (A ⊓ A.centralizer).property W.obj := by
    rw [property_inf]
    refine ⟨W.property,?_⟩
    rw [centralizer,centralizerClasses_property]
    exact fun Y hy => (centralizes_map_iff A.property.ι W ⟨Y,hy⟩).mpr (hw _)
  have b := (property_le_iff ..).mpr (h.center_le A) _ mem
  rw [centralizer,centralizerClasses_property,property_top] at b
  exact (s.transparent _).mpr fun Y => b Y trivial

end SuperAction

end CatLib.Transitive
