/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:53:21 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointProjector
public import CatLib.Classification.RankFive.Modular.AdjointParameter
public import CatLib.FusionCategory.Braid.Tower.TwoChannel
import Mathlib.Tactic.LinearCombination

/-! # The Hecke operator constructed from a fusion rule

An orientation of the dimension determines a local operator on the square
of the non-self-dual generator. Its braid relation follows from the two
compressions, without a braiding on the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
open BraidTower MonoidalLinear MonoidalPreadditive Category

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A B : C} {q : ℂ}

/-- The eigenvalues on the two channels are `q²` and `-q³`. -/
def operator (q : ℂ) (v : Retract B (A ⊗ A)) :=
  twoChannel (q ^ 2) (-(q ^ 2 + q ^ 3)) (v.r ≫ v.i)

theorem operator_square (q : ℂ) (v : Retract B (A ⊗ A)) :
    operator q v ≫ operator q v =
      (q ^ 5) • 𝟙 _ + (q ^ 2 - q ^ 3) • operator q v := by
  have h : (v.r ≫ v.i) ≫ (v.r ≫ v.i) = v.r ≫ v.i := by rw [assoc,v.retract_assoc]
  unfold operator
  rw [twoChannel.square _ _ h,
    show -(q^2 * (q^2 + -(q^2+q^3))) = q^5 by ring,
    show 2 * q^2 + -(q^2+q^3) = q^2 - q^3 by ring]

variable {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)
    (p : PivotalStructure C) (hp : p.IsSpherical)
    (nq : q ≠ 0) (dim : pivotalDimension ℂ p (e 3).rep = 1 + q + q⁻¹)
local notation "X" => SimpleClass.rep (e 3)
local notation "Y" => SimpleClass.rep (e 4)
local notation "d" => pivotalDimension ℂ p X

include h hp nq dim

theorem operator_braid (v : Retract Y (X ⊗ X)) :
    last X (operator q v) ≫ operator q v ▷ X ≫ last X (operator q v) =
      operator q v ▷ X ≫ last X (operator q v) ≫ operator q v ▷ X := by
  have a : leftProjector v ≫ leftProjector v = leftProjector v := by
    rw [leftProjector_eq,assoc,(leftRetract v).retract_assoc]
  have b : rightProjector v ≫ rightProjector v = rightProjector v := by
    rw [rightProjector_eq,assoc,(rightRetract v).retract_assoc]
  have l : operator q v ▷ X = twoChannel (q ^ 2) (-(q ^ 2 + q ^ 3)) (leftProjector v) := by
    simp only [operator,twoChannel,leftProjector,add_whiskerRight,smul_whiskerRight,id_whiskerRight]
  have r : last X (operator q v) =
      twoChannel (q ^ 2) (-(q ^ 2 + q ^ 3)) (rightProjector v) := by
    simp only [operator,twoChannel,rightProjector,last,whiskerLeft_add,whiskerLeft_smul,
      whiskerLeft_id,Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,Linear.comp_smul,
      id_comp,Iso.hom_inv_id]
  rw [l,r]
  obtain ⟨u⟩ := (projector_retracts h).2
  refine twoChannel.braid _ _ a b (left_right_left h p hp v u) (right_left_right h p hp v u) ?_
  have nz : d + 1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp (pivotal_ne h p hp).2.2
  apply mul_right_cancel₀ nz
  rw [zero_mul,add_mul,mul_assoc _ (d + 1)⁻¹,inv_mul_cancel₀ nz,dim]
  field_simp
  ring

theorem operator_trace (v : Retract Y (X ⊗ X)) :
    pivotalScalarTrace ℂ p (X ⊗ X) (operator q v) = q * d := by
  rw [operator,twoChannel,map_add,map_smul,map_smul,pivotalScalarTrace_id,
    pivotalScalarTrace_retract,pivotalDimension_tensor,pivotal_four h p hp,smul_eq_mul,smul_eq_mul]
  have e : d * q = q + q ^ 2 + 1 := by
    rw [dim,add_mul,inv_mul_cancel₀ nq]
    ring
  linear_combination q * d * e

end CatLib.AdjointThreeFour
