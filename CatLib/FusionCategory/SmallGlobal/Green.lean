/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:13:20 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.NinthRoot

/-! # The second modular data set of Green, Theorem 3.5

The last three labels are cyclically ordered. The primitive eighteenth root
is α, and the first twist in this triple is α⁻⁴.
-/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Green

abbrev Label := Fin 3 ⊕ Fin 3

def row (α : ℂ) : Fin 3 → ℂ := ![-α-α^2+α^5,α+α^2-α^4,α^4-α^5]

def link (α : ℂ) : Label → Label → ℂ
  | .inl i, .inl j => sign i * sign j
  | .inl i, .inr j => sign i * row α (i+j)
  | .inr j, .inl i => sign i * row α (i+j)
  | .inr _, .inr _ => 1

def twist (α : ℂ) : Label → ℂ :=
  Sum.elim ![1,α^6,α^12] ![(α^4)⁻¹,α^8,α^2]

theorem root {α : ℂ} (p : IsPrimitiveRoot α 18) :
    α^9 = -1 ∧ α^6-α^3+1 = 0 ∧ IsPrimitiveRoot ((α^4)⁻¹) 9 := by
  have h : α^9 = -1 := by
    have a : (α^9)^2 = 1 := (pow_mul α 9 2).symm.trans p.pow_eq_one
    exact (sq_eq_one_iff.mp a).resolve_left fun e => (by decide : ¬ 18 ∣ 9) (p.dvd_of_pow_eq_one _ e)
  refine ⟨h,?_,?_⟩
  · have nz : α^3+1 ≠ 0 := by
      intro e
      have v : α^6 = 1 := by linear_combination (α^3-1)*e
      exact (by decide : ¬ 18 ∣ 6) (p.dvd_of_pow_eq_one _ v)
    apply mul_right_cancel₀ nz
    linear_combination h
  apply IsPrimitiveRoot.inv
  refine ⟨by rw [← pow_mul,show 4*9 = 18*2 from rfl,pow_mul,p.pow_eq_one,one_pow],?_⟩
  intro l e
  rw [← pow_mul] at e
  have := p.dvd_of_pow_eq_one _ e
  omega

theorem powers {α : ℂ} (p : IsPrimitiveRoot α 18) (w : ℂ) (e : w = (α^4)⁻¹) :
    w^3 = α^6 ∧ w^6 = α^12 ∧ w^7 = α^8 ∧ w^4 = α^2 ∧
    w + w⁻¹ = row α 2 ∧ ∀ i : Fin 3, row α (i+1) = row α i ^ 2 - 2 := by
  obtain ⟨h,c,_⟩ := root p
  have v : w = -α^5 := by
    rw [e]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -h
  have s : w^3 = α^6 := by rw [v]; linear_combination -α^6*h
  refine ⟨s,by rw [show w^6 = (w^3)^2 by ring,s]; ring,?_,?_,?_,?_⟩
  · rw [show w^7 = w*(w^3)^2 by ring,s,v]
    linear_combination -α^8*h
  · rw [show w^4 = w*w^3 by ring,s,v]
    linear_combination -α^2*h
  · rw [v,show (-α^5)⁻¹ = α^4 by rw [← v,e,inv_inv]]
    change -α^5+α^4 = α^4-α^5
    ring
  intro i
  fin_cases i
  · change α+α^2-α^4 = (-α-α^2+α^5)^2-2
    linear_combination (-α^4 + α + 2)*c
  · change α^4-α^5 = (α+α^2-α^4)^2-2
    linear_combination (2-α^2)*c
  · change -α-α^2+α^5 = (α^4-α^5)^2-2
    linear_combination (-α^4+2*α^3-α^2-α+2)*c

end Green
end CatLib.SmallGlobal.Cubic
