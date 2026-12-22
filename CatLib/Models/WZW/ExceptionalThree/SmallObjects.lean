/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:01:59 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Grading
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Grading.SmallColumn

/-! # The neutral exceptional simple and the odd fundamental object -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] xuFusion
local instance : RigidCategory IX := xuFusion.rigid
open Finset

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]
    (p : Witt.Product ambient four (Witt.center ℂ V))
attribute [local instance] X_simple

theorem xu_vector : fusionFPDim ℂ X = δ := by
  let _ := SimpleClass.fintype ℂ S
  let _ := SimpleClass.fintype ℂ IX
  let h := ambient.reverse_etale A₁.X etale
  let := reverseBraiding S
  let := h.1.1
  exact (fusionFPDim_map ℂ free (RightModules.freeTensoratorIso A₁.X)
    (RightModules.freeTensorUnitIso A₁.X) (line 1)).trans (fp 1)

variable [Fintype (SimpleClass V)] (γ : FusionGrading ℂ V Parity)

theorem neutral_vector (G : IX ⥤ V) [G.Additive] [G.Linear ℂ] [G.Monoidal]
    (f : G.FullyFaithful) (e : γ.component ℂ V 1 = G.essImage) :
    ∃ x : SimpleClass V, γ.degree x = 1 ∧ fusionFPDim ℂ x.rep = δ := by
  let _ := SimpleClass.fintype ℂ IX
  let := FusionImage.simple ℂ G f X
  refine ⟨SimpleClass.of (G.obj X),?_,?_⟩
  · rw [← γ.component_simple_rep,e]
    exact ⟨X,⟨(SimpleClass.repOfIso _).symm⟩⟩
  · rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso (G.obj X))]
    exact (fusionFPDim_map ℂ G (fun A B => (Functor.Monoidal.μIso G A B).symm)
      (Functor.Monoidal.εIso G).symm X).trans xu_vector

omit [Fintype (SimpleClass V)] in
include p in
theorem witness_fundamental : ∃ m : SimpleClass V, fusionFPDim ℂ m.rep = Real.sqrt 3 := by
  let _ := SimpleClass.fintype ℂ four.C
  let : (show four.C ⥤ Center V from p.G).Braided := p.brG
  let : (show four.C ⥤ Center V from p.G).Additive := p.addG
  let H := (show four.C ⥤ Center V from p.G) ⋙ Center.forget V
  let Y := SlTwo.SU2.line 4 1
  have h : fusionFPDim ℂ (H.obj Y) = Real.sqrt 3 :=
    (fusionFPDim_map ℂ H (fun A B => (Functor.Monoidal.μIso H A B).symm)
      (Functor.Monoidal.εIso H).symm Y).trans
        ((SlTwo.SU2.line_fpDim 4 1).trans SlTwo.SU2.Four.fundamental)
  let := simple_of_fusionFPDim_lt_two ℂ (X:=H.obj Y) (by rw [h]; positivity)
    (by rw [h]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])
  exact ⟨SimpleClass.of (H.obj Y),(fusionFPDim_iso ℂ (SimpleClass.repOfIso _)).trans h⟩

theorem large : 3 < δ := by
  unfold δ
  nlinarith [Real.sqrt_nonneg 21,Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]

include p in
theorem mass (f : γ.IsFaithful) (g : Parity) :
    ∑ i ∈ univ.filter (fun i => γ.degree i = g), fusionFPDim ℂ i.rep ^ 2 = 3 + δ ^ 2 := by
  have t := FusionGrading.component_sum γ f g
  rw [witness_dim p,show Fintype.card Parity = 2 by decide] at t
  push_cast at t
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 from by norm_num)
  exact t.symm.trans (show 6*(2+δ) = 2*(3+δ^2) by rw [quadratic]; ring)

include p in
theorem odd_of_dimension (f : γ.IsFaithful) (x m : SimpleClass V) (a : γ.degree x = 1)
    (b : fusionFPDim ℂ x.rep = δ) (c : fusionFPDim ℂ m.rep = Real.sqrt 3) : γ.degree m ≠ 1 := by
  let u := fusionUnitClass (C:=V) ℂ
  have d : fusionFPDim ℂ u.rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have t : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have mx : m ≠ x := by rintro rfl; nlinarith [large]
  have mu : m ≠ u := by intro h; rw [h,d] at c; nlinarith
  have xu : x ≠ u := by intro h; rw [h,d] at b; linarith [large]
  intro h
  have sub : ({m,x,u} : Finset (SimpleClass V)) ⊆ univ.filter (fun i => γ.degree i = 1) := by
    simp [insert_subset_iff,h,a,u,γ.degree_unit]
  have l := sum_le_sum_of_subset_of_nonneg (f:=fun i => fusionFPDim ℂ i.rep ^ 2) sub
    (fun i _ _ => sq_nonneg _)
  rw [mass p γ f 1,sum_insert (by simp [mx,mu]),sum_insert (by simp [xu]),sum_singleton,
    b,c,d,t] at l
  linarith

end CatLib.WZW.ExceptionalThree
