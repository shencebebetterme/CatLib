/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:04:38 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Support

public import CatLib.FusionCategory.Braid.FiberLabels

/-! # Dimension of the neutral component in a fiber square -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open Frobenius FusionCenter
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]

theorem neutral_sum (d : FusionGrading k C G) :
    d.neutralClasses.fpDim =
      ∑ i : SimpleClass C, if d.degree i = 1 then fusionFPDim k i.rep ^ 2 else 0 := by
  rw [ClosedSimpleClasses.fpDim_eq_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d.degree i = 1
  · rw [ite_eq_left (show d.neutralClasses.mem i from h),ite_eq_left h]
  · rw [ite_eq_right (show ¬ d.neutralClasses.mem i from h),ite_eq_right h]

section
variable (η : FusionGrading k C (G × G))
local notation "S" => diagonalClasses η

theorem diagonal_sum [Fintype (SimpleClass (diagonalClasses η).Category)] :
    (diagonalGrading η).neutralClasses.fpDim = ∑ i : SimpleClass C,
      if η.degree i = (1,1) then fusionFPDim k i.rep ^ 2 else 0 := by
  let f (i : SimpleClass C) := if η.degree i = (1,1) then fusionFPDim k i.rep ^ 2 else 0
  have vanish : (∑ i : {i // ¬ (S).mem i}, f i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun heq => i.property ?_
    change (η.degree i.val).1 = (η.degree i.val).2
    rw [heq]
  have r : (diagonalGrading η).neutralClasses.fpDim = ∑ i, f i := by
    rw [neutral_sum,← Fintype.sum_subtype_add_sum_subtype (S).mem f,vanish,add_zero]
    refine Fintype.sum_equiv (S).simpleEquiv _ _ fun i => ?_
    let j := ((S).simpleEquiv i).1
    have hi : (η.degree j).1 = (η.degree j).2 := ((S).simpleEquiv i).property
    have h : η.degree j = (1,1) ↔ (diagonalGrading η).degree i = 1 :=
      ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (hi.symm.trans h)⟩
    have dim : fusionFPDim k i.rep = fusionFPDim k j.rep :=
      ((S).fpDim_obj i.rep).trans (fusionFPDim_iso k ((S).underlyingRepIso i).symm)
    unfold f
    rw [dim]
    by_cases z : (diagonalGrading η).degree i = 1
    · rw [ite_eq_left z,ite_eq_left (h.mpr z)]
    · rw [ite_eq_right z,ite_eq_right (mt h.mp z)]
  exact r
end

variable  [Fintype (SimpleClass (FusionProduct k C C))] (γ : FusionGrading k C G)
local notation "Q" => FusionProduct k C C
local notation "S" => diagonalClasses (productGrading γ γ)
local notation "T" => ofFusion k C C
set_option quotPrecheck false
local notation "J" => (ofFusion k C C).tensor.obj

variable [Fintype (SimpleClass (fiberSquare γ))]

theorem square_component {g : G} (X : fiberSquare γ)
    (h : (productGrading γ γ).component k Q (g,g) X.obj) :
    (squareGrading γ).component k (fiberSquare γ) g X := by
  intro i hi
  obtain ⟨f,hf⟩ := hi
  let e := (S).underlyingRepIso i
  have nz : e.hom ≫ f.hom ≠ 0 := by
    intro z
    apply hf
    apply (S).property.hom_ext
    exact (cancel_epi e.hom).mp (by simpa using z)
  exact congrArg Prod.fst (h ((S).simpleEquiv i).1 ⟨_,nz⟩)

theorem square_neutral_dim :
    (squareGrading γ).neutralClasses.fpDim = γ.neutralClasses.fpDim ^ 2 := by
  rw [diagonal_sum,neutral_sum,sq,← (pairClasses k C C).sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [productGrading_degree,fusionFPDim_iso k (exteriorRep k i j),fusionProduct_objFPDim,mul_pow]
  by_cases hi : γ.degree i = 1 <;> by_cases hj : γ.degree j = 1 <;> simp [hi,hj]

end CatLib.DiagonalBraid
