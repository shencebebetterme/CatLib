/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:33:47 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedCentralConstituents
public import CatLib.FusionCategory.Sphericalization.InductionGram

/-! # Comparing restriction coefficients in the cubic fixed-invertible branch -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Equation (5.2). The constant coefficient of the squared dimension is six
in the cubic basis consisting of one and the two noninvertible dimensions. -/
theorem fixed_dimension_expansion (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (row : ∀ i j, categoryTable ℂ e 1 i j = if j = fixedAction i then 1 else 0) :
    let d i := positiveLiftDimension sd (e i)
    ∃ r p q : ℤ, (r=1 ∨ r= -1) ∧ d 0 = 1 ∧ d 1 = (r:ℂ) ∧
      signedSquaredDimension sd = 6 + (p:ℂ)*d 2 + (q:ℂ)*d 3 := by
  intro d
  let t := Parameters.read (signedTensor sd e)
  let H := dimensionCharacters sd
  have dim (i : Fin 4) : d i = (H.signed (e i) : ℂ) := (H.signed_eq (e i)).symm
  obtain ⟨r,rs,gs,_,_,_,dr,_,fr⟩ := fixed_signed_normal_form sd e hu row
  have unit : d 0 = 1 := by rw [dim,hu,H.signed_unit,Complex.ofReal_one]
  have gen : d 1 = (r:ℂ) := by rw [dim,gs]; norm_cast
  have mul (i j : Fin 4) : d i*d j = ∑ k, (t.tensor i j k:ℂ)*d k := by
    have eq : t.tensor = signedTensor sd e := read_signedTensor sd e hu
    simp only [dim,eq,signedTensor]
    exact_mod_cast (H.signed_product (e i) (e j)).trans (e.sum_comp _).symm
  have x := mul 2 2
  have y := mul 3 3
  change t.d = r at dr
  change t.f = r at fr
  simp [Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit,gen,dr,fr] at x y
  refine ⟨r,t.g+t.i,t.h+t.j,rs,unit,gen,?_⟩
  change (∑ i, positiveLiftDimension sd i^2) = _
  rw [← e.sum_comp]
  change (∑ i, d i^2) = _
  rw [Fin.sum_univ_four,unit,gen]
  push_cast
  rcases rs with rfl | rfl <;> norm_num at x y ⊢ <;> linear_combination x + y

/-- Independence of the cubic dimensions recovers the signed multiplicity
of the invertible lift in any object of dimension half the squared dimension. -/
theorem fixed_integer_constant {x y E : ℂ} {r p q : ℤ}
    (expansion : E = 6+(p:ℂ)*x+(q:ℂ)*y) (ind : LinearIndependent ℚ ![(1:ℂ),x,y])
    (w : Fin 4 → ℤ) (unit : w 0 = 1)
    (dim : E/2 = (w 0:ℂ) + (w 1:ℂ)*(r:ℂ) + (w 2:ℂ)*x + (w 3:ℂ)*y) :
    r * w 1 = 2 := by
  let c : Fin 3 → ℚ := ![((2*(r*w 1-2):ℤ):ℚ),((2*w 2-p:ℤ):ℚ),((2*w 3-q:ℤ):ℚ)]
  have dep : ∑ i, c i • ![(1:ℂ),x,y] i = 0 := by
    simp [c,Fin.sum_univ_three,Rat.smul_def,Matrix.cons_val,unit,expansion] at dim ⊢
    linear_combination -2 * dim
  have h := Fintype.linearIndependent_iff.mp ind c dep 0
  change ((2*(r*w 1-2):ℤ):ℚ) = 0 at h
  have eq : 2*(r*w 1-2)=0 := by exact_mod_cast h
  omega

variable (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]

/-- The dimension of a central simple is the difference of the multiplicities of
the two signs, weighted by the canonical lift dimensions. -/
theorem fixed_restriction_dimension (e : Fin 4 ≃ SimpleClass C) (B : SimpleClass (Center (Cover sd))) :
    let m (b : Bool) (i : Fin 4) := restrictionCoeff ℂ (Center.forget (Cover sd)) (simpleClasses sd (b,e i)) B
    pivotalDimension ℂ (coverPivotal sd) B.rep.1 =
      ∑ i, ((m false i:ℂ) - m true i) * positiveLiftDimension sd (e i) := by
  intro m
  rw [pivotalDimension_sum_simples ℂ (coverPivotal sd) B.rep.1,← (simpleClasses sd).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dimension_signed_simple,Bool.false_eq_true,ite_true,ite_false]
  change (m true i:ℂ) * (-_) + (m false i:ℂ)*_ = _
  ring

end CatLib.RankFour
