/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:57:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityFull

/-! # The mass of the neutral component and the module quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange.Full
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

open BlockMorita LocalBlock LocalTrace
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive
variable {U V J : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Simple J] (hj : block u v J)

local notation "LeftBlock" => Block u u
local notation "R" => Block v v
local notation "d" => data hj
local notation "B" => Admissible.Total (OrbitData.admissible (data hj))
local notation "I" => Admissible.incl (OrbitData.admissible (data hj))
local notation "H" => Pair (OrbitData.cut (data hj))
local notation "G" => Admissible.grading (OrbitData.admissible (data hj))
local notation "M" => orbit (block u u) J
local notation "F" => rightOrbit (Jᘁ : A) (orbit (block u u) J)

attribute [local instance] OrbitData.simple_odd FusionGrading.neutralFusionCategory

def secondLabels : Labels v v ≃ RestrictedLabels F where
  toFun i := ⟨i.val,other hj i.property⟩
  invFun i := ⟨i.val,(d).supF _ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def evenLabels : SimpleClass LeftBlock × SimpleClass R ≃
    {i : SimpleClass B // (G).degree i = 1} :=
  ((labelsEquiv u u).prodCongr ((labelsEquiv v v).trans (secondLabels hj))).trans (d).evenEquiv

def evenIso (i : SimpleClass LeftBlock) (j : SimpleClass R) :
    (evenLabels hj (i,j)).val.rep ≅ (I).obj (both hj i.rep j.rep) := by
  let ij := (labelsEquiv u u i,secondLabels hj (labelsEquiv v v j))
  let t := (d).evenLabel ij
  exact (d).admissible.repIso t ≪≫ (I).mapIso (Pair.iso (X := Pair.label t)
    (Y := both hj i.rep j.rep) rfl
    (LinearTensorProduct.pureIso (labelsEquiv_rep u u i) (labelsEquiv_rep v v j)))

theorem neutral_fp : (G).neutralClasses.fpDim = fusionGlobalFPDim (C := LeftBlock) ℂ ^ 2 := by
  let := SimpleClass.fintype ℂ LeftBlock
  let := SimpleClass.fintype ℂ R
  let K : Block u v := ⟨J,hj⟩
  let : Simple K.obj := inferInstanceAs (Simple J)
  let := LocalBlock.simple u v K
  rw [ClosedSimpleClasses.fpDim_eq_sum,
    Finset.sum_subtype (p := fun i => (G).degree i = 1) _ (fun _ => by simp [FusionGrading.neutralClasses]),
    pow_two]
  have e : fusionGlobalFPDim (C := LeftBlock) ℂ * fusionGlobalFPDim (C := LeftBlock) ℂ =
      fusionGlobalFPDim (C := LeftBlock) ℂ * fusionGlobalFPDim (C := R) ℂ :=
    congrArg (fusionGlobalFPDim (C := LeftBlock) ℂ * ·) (Local.diagonal_fpDim u v K)
  rw [e,fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass LeftBlock)),
    fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass R)),← (evenLabels hj).sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fusionFPDim_iso ℂ (evenIso hj i j),both_fp,mul_pow]
  rfl

theorem neutral_cat (s : ∀ i : SimpleClass LeftBlock, i.rep ≅ (doubleDual LeftBlock).obj i.rep)
    (t : ∀ i : SimpleClass ((G).Component 1), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso ℂ t = categoricalDimOfIso ℂ s ^ 2 := by
  rw [(d).neutral_product,(d).other_diagonal,(d).orbit_dimension,← pow_two,
    diagonal_dimension u s]
  rfl

theorem fp_of_all (ordinary : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], FPDivisibility T) :
    IsIntegral ℤ (fusionGlobalFPDim (C := LeftBlock) ℂ ^ 2 / fusionFPDim ℂ (blockEnd hj)) := by
  let Y := (I).obj (d).odd
  have h := graded_fpDivisibility ordinary G (faithful_of_odd G Y (d).odd_degree) Y
  rw [neutral_fp hj,odd_fp hj] at h
  exact h

theorem fp_of_pseudo (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)
    (pu : IsPseudoUnitary LeftBlock) :
    IsIntegral ℤ (fusionGlobalFPDim (C := LeftBlock) ℂ ^ 2 / fusionFPDim ℂ (blockEnd hj)) := by
  let := SimpleClass.fintype ℂ LeftBlock
  let := SimpleClass.fintype ℂ ((G).Component 1)
  let Y := (I).obj (d).odd
  have hf := faithful_of_odd G Y (d).odd_degree
  have f : fusionGlobalFPDim (C := (G).Component 1) ℂ = fusionGlobalFPDim (C := LeftBlock) ℂ ^ 2 :=
    (G).globalFPDim_neutral_eq.trans (neutral_fp hj)
  have pb := pseudoUnitary_of_corner G hf pu (simpleDoubleDualIso ℂ) (simpleDoubleDualIso ℂ)
    (neutral_cat hj _ _) f
  have h := graded_divisibility_fpDim global G hf Y pb
  rw [f,odd_fp hj] at h
  exact h

end CatLib.Frobenius.Exchange.Full
