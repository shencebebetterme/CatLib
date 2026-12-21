/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:30:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiFermion
public import CatLib.FusionCategory.Pointed.FermionComplement
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.MugerRibbonSplitting

/-! # Splitting off the pointed modular factor

For generalized Tambara–Yamagami rules, separate the fermion by a
character of the invertibles. Its kernel is a nondegenerate pointed
subcategory. Its centralizer has dimension four and is nonpointed,
which is the Ising case. See Natale, arXiv:1110.1686, Theorem 5.5.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false

section Pointed
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

/-- Pointedness of the full fusion subcategory is equivalent to containment
in the pointed part of the ambient category. -/
theorem ClosedSimpleClasses.pointed_iff_le_invertibles (S : ClosedSimpleClasses k C) :
    IsPointedTensorCategory (C := S.Category) ↔ S ≤ invertibles k C := by
  let := SimpleClass.fintype k S.Category
  have dim (a : SimpleClass S.Category) :
      fusionFPDim k a.rep = fusionFPDim k (S.simpleEquiv a).val.rep := by
    rw [S.fpDim_obj, fusionFPDim_iso k (S.underlyingRepIso a)]
  constructor
  · intro pt i hi
    let a := S.simpleEquiv.symm ⟨i, hi⟩
    have eq := dim a
    rw [show S.simpleEquiv a = ⟨i, hi⟩ from S.simpleEquiv.apply_symm_apply _,
      fusionFPDim_rep_of_invertible k a (pt _ inferInstance)] at eq
    exact tensorInvertible_of_fusionFPDim_sq k i (by rw [← eq, one_pow])
  · intro le X hx
    let a := SimpleClass.of X
    have inv : IsTensorInvertible (S.simpleEquiv a).val.rep := le (S.simpleEquiv a).property
    have one := (dim a).trans (fusionFPDim_rep_of_invertible k _ inv)
    exact (tensorInvertible_of_fusionFPDim_sq k a (by rw [one, one_pow])).of_iso
      (SimpleClass.repOfIso X)

end Pointed

namespace HasGeneralizedTambaraYamagamiRules
section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C)
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "γ" => fusionUniversalGrading k C
include h

/-- A pointed nondegenerate subcategory has nonpointed centralizer of
dimension four for a suitable choice of the complement to the fermion. -/
theorem complement_of_neutral_fermion (nd : IsMugerNondegenerate C)
    (pairing : ∃ g : SimpleClass C, IsFermion g.rep ∧
      ∀ j, (γ).degree j = 1 ↔ j = fusionUnitClass k ∨ j = g) :
    ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
      ∃ f : SimpleClass C, IsFermion f.rep ∧ (P).centralizer.mem f ∧
        S ⊔ (P).centralizer = (P) ∧
        ∀ i, (P).centralizer.mem i ↔ i = fusionUnitClass k ∨ i = f := by
  obtain ⟨f, hf, pair⟩ := pairing
  have eq : (P).centralizer = (γ).neutralClasses := by
    have e : (P).centralizer.property = (γ).neutralClasses.property := by
      rw [ClosedSimpleClasses.centralizer, centralizerClasses_property,
        ClosedSimpleClasses.invertibles_property, (adjoint_pointed_centralizers (k := k) nd).2,
        ← fusionUniversalGrading_neutral k C]
      rfl
    exact le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp e.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp e.ge)
  have tr : (P).centralizer.mem f := by rw [eq]; exact (pair f).mpr (Or.inr rfl)
  have sub : (P).centralizer ≤ (P) := by
    rw [eq]
    exact fun _ hi => h.invertible_of_neutral k hi
  obtain ⟨S, le, nf, join⟩ := hf.exists_pointed_complement tr
  have gen := join _ sub tr
  have dis : S ⊓ (P).centralizer = ClosedSimpleClasses.trivial k := by
    apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
    rintro i ⟨hi, hc⟩
    rw [eq] at hc
    exact ((pair i).mp hc).resolve_right (fun e => nf (e ▸ hi))
  have ns : IsMugerNondegenerate S.Category := by
    apply S.nondegenerate_iff_inf_centralizer.mpr
    apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
    have inc : S ≤ (P).centralizer.centralizer :=
      le.trans (P).le_centralizer_centralizer
    have b : S ⊓ S.centralizer ≤ (P).centralizer := by
      conv => rhs; rw [← gen, ClosedSimpleClasses.centralizer_sup]
      exact le_inf inf_le_right (inf_le_left.trans inc)
    exact (le_inf (inf_le_left : S ⊓ S.centralizer ≤ S) b).trans dis.le
  have dim := S.fpDim_mul_eq_sup_mul_inf (P).centralizer
  rw [gen, dis, ClosedSimpleClasses.fpDim_trivial, mul_one, eq, h.neutral_fpDim_two k nd] at dim
  have four := S.fpDim_mul_centralizer_of_nondegenerate ns
  rw [h.global_eq_twice_pointed k, ← dim] at four
  refine ⟨S, S.pointed_iff_le_invertibles.mpr le, ns, (S.nondegenerate_centralizer_iff ns).mpr nd,
    mul_left_cancel₀ S.fpDim_pos.ne' (four.trans (by ring)), ?_, f, hf, tr, gen, by rw [eq]; exact pair⟩
  intro pt
  have top : (⊤ : ClosedSimpleClasses k C) ≤ (P) :=
    (S.sup_centralizer_of_nondegenerate ns).ge.trans
      (sup_le le (S.centralizer.pointed_iff_le_invertibles.mp pt))
  apply h.nonpointed
  intro X hx
  have inv : IsTensorInvertible (SimpleClass.of X).rep := top (show
    (⊤ : ClosedSimpleClasses k C).mem (SimpleClass.of X) from trivial)
  exact inv.of_iso (SimpleClass.repOfIso X)

end

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C)
local notation "P" => ClosedSimpleClasses.invertibles ℂ C
local notation "γ" => fusionUniversalGrading ℂ C
include h

/-- A pointed nondegenerate subcategory has nonpointed centralizer of
dimension four for a suitable choice of the complement to the fermion. -/
theorem exists_fermion_complement (nd : IsMugerNondegenerate C) :
    ∃ S : ClosedSimpleClasses ℂ C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
      ∃ f : SimpleClass C, IsFermion f.rep ∧ (P).centralizer.mem f ∧
        S ⊔ (P).centralizer = (P) ∧
        ∀ i, (P).centralizer.mem i ↔ i = fusionUnitClass ℂ ∨ i = f := by
  exact h.complement_of_neutral_fermion ℂ nd (h.exists_neutral_fermion nd)

/-- A pointed nondegenerate subcategory has nonpointed centralizer of
dimension four for a suitable choice of the complement to the fermion. -/
theorem exists_pointed_factor (nd : IsMugerNondegenerate C) :
    ∃ S : ClosedSimpleClasses ℂ C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) := by
  obtain ⟨S, pt, ns, nc, d, np, _⟩ := h.exists_fermion_complement nd
  exact ⟨S, pt, ns, nc, d, np⟩

end

section
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C)
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "γ" => fusionUniversalGrading k C
include h

/-- A pointed nondegenerate subcategory has nonpointed centralizer of
dimension four for a suitable choice of the complement to the fermion. -/
theorem exists_fermion_complement_over (nd : IsMugerNondegenerate C) :
    ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
      ∃ f : SimpleClass C, IsFermion f.rep ∧ (P).centralizer.mem f ∧
        S ⊔ (P).centralizer = (P) ∧
        ∀ i, (P).centralizer.mem i ↔ i = fusionUnitClass k ∨ i = f := by
  exact h.complement_of_neutral_fermion k nd (h.exists_neutral_fermion_over k nd)

/-- A pointed nondegenerate subcategory has nonpointed centralizer of
dimension four for a suitable choice of the complement to the fermion. -/
theorem exists_pointed_factor_over (nd : IsMugerNondegenerate C) :
    ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) := by
  obtain ⟨S, pt, ns, nc, d, np, _⟩ := h.exists_fermion_complement_over k nd
  exact ⟨S, pt, ns, nc, d, np⟩

end

section Ribbon
open DeligneTensorProduct
open scoped CategoryTheory.Prod
attribute [local instance] fusionProductCategory productBraiding
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C)
include h

/-- The forward implication of Natale 5.5. Multiplication splits the given
ribbon as the Deligne product of a pointed modular factor and a nonpointed
modular factor of dimension four, with the two restricted twists. -/
theorem ribbon_splitting_over (nd : IsMugerNondegenerate C) (r : RibbonStructure C) :
    ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
      ∃ t : RibbonStructure (FusionProduct k S.Category S.centralizer.Category),
        (∀ X Y, t.θ.hom.app ((ofFusion k S.Category S.centralizer.Category).tensor.obj.obj (X,Y)) =
          (ofFusion k S.Category S.centralizer.Category).tensor.obj.map
            ((r.pullback S.property.ι).θ.hom.app X ×ₘ
              (r.pullback S.centralizer.property.ι).θ.hom.app Y)) ∧
        RibbonStructure.EquivalentOver k r t := by
  obtain ⟨S, pt, ns, nc, dim, np⟩ := h.exists_pointed_factor_over k nd
  exact ⟨S, pt, ns, nc, dim, np, S.mugerRibbonSplitting ns r⟩

end Ribbon

section Ribbon
open DeligneTensorProduct
open scoped CategoryTheory.Prod
attribute [local instance] fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C)
include h

/-- The forward implication of Natale 5.5. Multiplication splits the given
ribbon as the Deligne product of a pointed modular factor and a nonpointed
modular factor of dimension four, with the two restricted twists. -/
theorem ribbon_splitting (nd : IsMugerNondegenerate C) (r : RibbonStructure C) :
    ∃ S : ClosedSimpleClasses ℂ C, IsPointedTensorCategory (C := S.Category) ∧
      IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
      S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
      ∃ t : RibbonStructure (FusionProduct ℂ S.Category S.centralizer.Category),
        (∀ X Y, t.θ.hom.app ((ofFusion ℂ S.Category S.centralizer.Category).tensor.obj.obj (X,Y)) =
          (ofFusion ℂ S.Category S.centralizer.Category).tensor.obj.map
            ((r.pullback S.property.ι).θ.hom.app X ×ₘ
              (r.pullback S.centralizer.property.ι).θ.hom.app Y)) ∧
        RibbonStructure.EquivalentOver ℂ r t := by
  exact h.ribbon_splitting_over ℂ nd r

end Ribbon
end HasGeneralizedTambaraYamagamiRules
end CatLib
