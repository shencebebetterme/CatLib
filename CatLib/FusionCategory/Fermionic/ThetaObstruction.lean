/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:09:49 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.ThetaExtension
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # The obstruction to descending through PSL₂(ℤ) from charge conjugation -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate Matrix MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "t" => twistScalar ℂ r
variable (B : Sector r)

open Matrix

/-- Nontrivial duality on the quotient rules out extension even projectively.
The two representatives of one orbit are never dual to one another. -/
theorem self_dual_of_psl (ρ : PSL(2,ℤ) →* PGL(B.Label,ℂ))
    (e : ρ (ThetaGroup.project ModularGroup.S) = ProjGenLinGroup.mk B.inversion)
    (i : B.Label) : fusionDualClass ℂ i.val = i.val := by
  have h : ThetaGroup.project (ModularGroup.S ^ 2) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact SpecialLinearGroup.mem_center_iff.mpr ⟨-1,by decide,by decide⟩
  have central : B.inversion ^ 2 ∈ Subgroup.center (GL B.Label ℂ) := by
    rw [← ProjGenLinGroup.mk_eq_one,map_pow,← e,← map_pow,← map_pow,h,map_one]
  rw [GeneralLinearGroup.center_eq_range_scalar,MonoidHom.mem_range] at central
  obtain ⟨z,hz⟩ := central
  have eq := congrArg (fun g : GL B.Label ℂ => g.val i i) hz
  change (Matrix.scalar B.Label (z : ℂ)) i i = (B.normalized ^ 2) i i at eq
  by_contra ne
  simp [B.charge,Ne.symm ne,Ne.symm (B.dual_ne_flip i.val)] at eq

end CatLib.Fermionic.Sector