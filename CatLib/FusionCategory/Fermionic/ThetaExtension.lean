/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:06:07 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Theta
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! # Extension of the theta action when twists square to one -/

@[expose] public section
noncomputable section
namespace CatLib.ThetaGroup
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

abbrev project : SL(2,ℤ) →* PSL(2,ℤ) := QuotientGroup.mk' _

/-- Map S and T to the same involution. -/
theorem parity {H : Type*} [Group H] (s : H) (sq : s ^ 2 = 1) :
    ∃ ρ : PSL(2,ℤ) →* H, ρ (project S) = s ∧ ρ (project (T ^ 2)) = 1 := by
  obtain ⟨f,a,b⟩ := ModularGroupPresentation.exists_hom s s
    (by rw [show 4 = 2*2 from rfl,pow_mul,sq,one_pow])
    (by rw [← pow_two,sq,one_pow])
  have k : Subgroup.center SL(2,ℤ) ≤ f.ker := by
    intro g hg
    obtain ⟨r,hr,m⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
    rw [Fintype.card_fin] at hr
    rw [MonoidHom.mem_ker]
    rcases sq_eq_one_iff.mp hr with rfl|rfl
    · rw [show g = 1 from Subtype.ext m.symm,map_one]
    rw [show g = S^2 from Subtype.ext (m.symm.trans (by decide)),map_pow,a,sq]
  refine ⟨QuotientGroup.lift _ f k,a,?_⟩
  change f (T^2) = _
  rw [map_pow,b,sq]

end CatLib.ThetaGroup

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


theorem normalized_real (h : ∀ i, t i ^ 2 = 1) : B.normalizedᴴ = B.normalized := by
  have real (i : L) : conj (t i) = t i := by
    rcases sq_eq_one_iff.mp (h i) with e|e <;> simp [e]
  have c (i j : L) : conj (S i j) = S i j := by
    have u : t i * t j ≠ 0 := mul_ne_zero
      (fun z => by simpa [z] using h i) (fun z => by simpa [z] using h j)
    apply mul_left_cancel₀ u
    have eq := congrArg conj (sMatrix_balancing_sum r i j)
    simp only [map_mul,map_sum,real,map_natCast,ribbonTrace_id_eq_ribbonSimpleDimension,
      ribbonSimpleDimension_real] at eq
    rw [eq]
    simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using (sMatrix_balancing_sum r i j).symm
  ext i j
  change conj (S j.val i.val / B.scale) = S i.val j.val / B.scale
  rw [map_div₀,c,B.scale_real,r.sMatrix_comm ℂ]

/-- In this case even a linear PSL₂(ℤ) representation exists. -/
theorem extends_psl (h : ∀ i, t i ^ 2 = 1) :
    ∃ ρ : PSL(2,ℤ) →* GL B.Label ℂ,
      (ρ (ThetaGroup.project ModularGroup.S)).val = B.normalized ∧
      (ρ (ThetaGroup.project (ModularGroup.T ^ 2))).val = B.squaredTwist := by
  have sqr : B.inversion ^ 2 = 1 := by
    apply Units.ext
    change B.normalized ^ 2 = 1
    simpa only [sq,B.normalized_real h] using B.unitary
  obtain ⟨ρ,s,v⟩ := ThetaGroup.parity _ sqr
  refine ⟨ρ,by rw [s]; rfl,?_⟩
  rw [v]
  simp [squaredTwist,h]

end CatLib.Fermionic.Sector