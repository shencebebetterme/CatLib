/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Rules
public import CatLib.Classification.RankThree.SphericalCover.SignedCover
public import CatLib.Classification.RankThree.Cubic.CyclotomicSigned

/-! # The categorical signed character in the rank-three presentation -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open SelfDualSphericalization CatLib.RankTwo
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

open scoped CatLib.SelfDualSphericalization.Cover

/-- Dimension of the chosen positive lift at a numbered simple. -/
def liftDimension (i : Fin 3) : ℂ := quantumDimension ℂ (lift sd (e i).rep).1.hom

omit [Fintype (SimpleClass C)] in
include hu in
theorem liftDimension_unit : liftDimension sd e 0 = 1 := by
  let P := coverPivotal sd
  rw [liftDimension, hu]
  have v := congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm (pivotalDimension_iso P (positiveUnitIso sd))
  exact (coverPivotal_dimension sd (positive sd (fusionUnitClass ℂ))).symm.trans (v.trans (pivotalDimension_unit P))

include hu in
/-- The dimensions of the distinguished lifts satisfy the signed quadratic
multiplication equations. Its coefficients come from the actual fusion spaces. -/
theorem canonicalSignedCharacter :
    let c := fun i j l => signedCoefficient sd (e i) (e j) (e l)
    SignedCharacter (c 1 1 2) (c 2 2 1) (c 1 1 1) (c 2 2 2) (liftDimension sd e) := by
  classical
  let a := liftDimension sd e
  let c := fun i j l => signedCoefficient sd (e i) (e j) (e l)
  have mul (i j : Fin 3) : a i * a j = ∑ l : Fin 3, (c i j l : ℂ) * a l := by
    calc
      _ = ∑ l : SimpleClass C, (signedCoefficient sd (e i) (e j) l : ℂ) * quantumDimension ℂ (lift sd l.rep).1.hom := by
        simpa [a, liftDimension, signedCoefficient] using dimension_product sd (e i) (e j)
      _ = _ := (e.sum_comp _).symm
  have unit (i j : Fin 3) : c i j 0 = if i = j then 1 else 0 := by
    dsimp only [c]
    rw [hu, signedCoefficient_unit]
    simp
  have xx := mul 1 1
  have yy := mul 2 2
  have xy := mul 1 2
  have xyp : c 1 2 1 = c 1 1 2 := signedCoefficient_swap_last sd _ _ _
  have xyq : c 1 2 2 = c 2 2 1 := signedCoefficient_swap_outer sd _ _ _
  have du : a 0 = 1 := liftDimension_unit sd e hu
  refine ⟨du, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, pow_two, unit, du] using xx
  · simpa [Fin.sum_univ_three, pow_two, unit, du] using yy
  · simpa [Fin.sum_univ_three, unit, xyp, xyq] using xy

end CatLib.RankThree
