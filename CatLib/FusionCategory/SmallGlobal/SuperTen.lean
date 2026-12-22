/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:54:53 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.ModularTen
public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.Center.LagrangianRank

/-! # The super-modular case of dimension ten -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical goldenRatio IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "R" => Real.sqrt 5
local notation "A" => ((5 + Real.sqrt 5)/2)

attribute [local instance] ClosedSimpleClasses.ExactFactorization.subBraided subLabels

theorem MixedTen.super {p : PivotalStructure C} (h : MixedTen p) (s : SuperCenter ℂ C) :
    Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) h.second.centralizer.Category) := by
  let j := s.toLinearBraidedEmbedding.restrict h.first.centralizer.property (by
    intro X
    rw [centralizer,centralizerClasses_property]
    exact fun Y _ => (s.transparent _).mp (s.F.obj_mem_essImage X) Y)
  let l := j.restrict h.second.centralizer.property (by
    intro X
    change (centralizerClasses ℂ h.second.property).property (j.F.obj X)
    rw [centralizerClasses_property]
    intro Y _
    apply (centralizes_map_iff h.first.centralizer.property.ι _ _).mp
    exact (s.transparent _).mp (s.F.obj_mem_essImage X) Y.obj)
  let := FusionImage.isEquivalence_of_globalFPDim ℂ l.F l.ff
    ((SVec.globalFPDim ℂ).trans h.size.symm)
  exact ⟨{ equiv := l.F.asEquivalence
           linear := l.linear
           additive := l.additive
           braided := l.braided }⟩

/-- In dimension ten the remaining pointed factor of the nonintegral
branch is the given super center. In the pointed case its nondegenerate
complement is the pointed category of dimension five. -/
theorem super_ten (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ)) (s : SuperCenter ℂ C) :
    (∃ S : ClosedSimpleClasses ℂ C, S.fpDim = 5 ∧ IsMugerNondegenerate S.Category ∧
      IsPointedTensorCategory (C := S.Category) ∧
      Nonempty (LinearBraidedEquivalence ℂ (FusionProduct ℂ (SVec ℂ) S.Category) C)) ∨
    (∃ h : MixedTen P, Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) h.second.centralizer.Category)) := by
  by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
  · left
    have fp : fusionGlobalFPDim (C := C) ℂ = 10 := by exact_mod_cast (weak_eq P hs hw).trans dim
    have val : fusionGlobalFPDim (C := C) ℂ = ((2*5 : ℕ):ℝ) := by norm_num;exact fp
    have pt : IsPointedTensorCategory (C := C) := by
      by_contra np
      have proper : centralizerClasses ℂ (⊤ : ObjectProperty C) ≠ ⊤ := by
        intro e
        have eq := s.center_dimension
        rw [e,fpDim_top,fp] at eq
        norm_num at eq
      have prime : Nat.Prime 5 := by decide
      have eq := center_eq prime (by decide) val np proper
      obtain ⟨i,t,odd,di,out⟩ := s.exists_odd_simple_outside_center
        (integral_twice_prime prime (by decide) val) (by rw [fp];norm_num)
      have ni : ¬ IsTensorInvertible i.rep := by
        intro inv
        have z : (centralizerClasses ℂ (⊤ : ObjectProperty C)).mem i := by rw [eq];exact inv
        exact out fun Y => z Y trivial
      rw [nonunit_degree prime (by decide) val i ni] at di
      have ht : 2 = t := by exact_mod_cast di
      exact (by decide : ¬ Odd 2) (ht.symm ▸ odd)
    obtain ⟨S,nd,u,⟨E⟩⟩ := s.exists_pointed_factorization pt
    refine ⟨S,?_,nd,u,⟨E⟩⟩
    have e := fusionGlobalFPDim_equivalence ℂ E.equiv
    rw [fp,fusionProduct_globalFPDim,SVec.globalFPDim] at e
    change 2 * S.fpDim = 10 at e
    linarith
  obtain ⟨h⟩ := ten_mixed P hs dim hw
  exact .inr ⟨h,h.super s⟩

end CatLib.SmallGlobal
