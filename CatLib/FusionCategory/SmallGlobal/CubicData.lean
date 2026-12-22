/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:14:40 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Green

/-! # Galois comparison of the S and T matrices in global dimension nine -/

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
open Polynomial

theorem compare (T : Table r) {α : ℂ} (p : IsPrimitiveRoot α 18) :
    ∃ e : Label ≃ SimpleClass C, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, e (.inl 0) = fusionUnitClass ℂ ∧
      (∀ i j, S (e i) (e j) = σ (link α i j)) ∧
      (∀ i, twistScalar ℂ r (e i) = σ (twist α i)) := by
  let w := twistScalar ℂ r (T.B 0)
  let v := (α^4)⁻¹
  have pv : IsPrimitiveRoot v 9 := (root p).2.2
  have pw : IsPrimitiveRoot w 9 := T.primitive
  obtain ⟨σ,h⟩ := exists_complex_lift_of_minpoly_root (pv.isIntegral (by decide))
    (show Polynomial.aeval w (minpoly ℤ v) = 0 by
      rw [← cyclotomic_eq_minpoly pv (by decide),cyclotomic_eq_minpoly pw (by decide)]
      exact minpoly.aeval ..)
  obtain ⟨v3,v6,v7,v4,dim₂,step⟩ := powers p v rfl
  have q (i) : T.q i = σ (row α i) := by
    have last : T.q 2 = σ (row α 2) := by
      rw [← dim₂,map_add,map_inv₀ σ v,h]
      exact T.dimension_two
    have first : T.q 0 = σ (row α 0) := by
      change T.q (2+1) = σ (row α (2+1))
      rw [T.step,step,last,map_sub,map_pow,map_ofNat]
    have middle : T.q 1 = σ (row α 1) := by
      change T.q (0+1) = σ (row α (0+1))
      rw [T.step,step,first,map_sub,map_pow,map_ofNat]
    fin_cases i
    · exact first
    · exact middle
    exact last
  have sg (i) : σ (sign i) = sign i := by fin_cases i <;> simp [sign]
  refine ⟨Equiv.ofBijective _ T.bij,σ,T.unit,?_,?_⟩
  · change ∀ i j, S (Sum.elim T.A T.B i) (Sum.elim T.A T.B j) = _
    rintro (i|i) (j|j)
    · simp [link,T.aa,sg]
    · simp [link,T.ab,sg,q]
    · simp [link,sMatrix_swap r (T.B i) (T.A j),T.ab,sg,q]
    simp [link,T.bb]
  change ∀ i, twistScalar ℂ r (Sum.elim T.A T.B i) = _
  obtain ⟨t0,t1,t2,t4,t5⟩ := T.twists
  rintro (i|i)
  · fin_cases i
    · exact t0.trans (map_one σ).symm
    · exact t1.trans (show w^3 = σ (α^6) by rw [← v3,map_pow,h])
    exact t2.trans (show w^6 = σ (α^12) by rw [← v6,map_pow,h])
  fin_cases i
  · exact h.symm
  · exact t4.trans (show w^7 = σ (α^8) by rw [← v7,map_pow,h])
  exact t5.trans (show w^4 = σ (α^2) by rw [← v4,map_pow,h])

/-- Yu, Theorem 4.8 at the level of modular data. The same rational
automorphism sends both of Green's matrices to those of the given category. -/
theorem data (dim : (∑ i, d i ^ 2) = 9) {α : ℂ} (p : IsPrimitiveRoot α 18) :
    IsPointedTensorCategory (C := C) ∨ (r.IsModular ℂ ∧
    ∃ e : Label ≃ SimpleClass C, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, e (.inl 0) = fusionUnitClass ℂ ∧
      (∀ i j, S (e i) (e j) = σ (link α i j)) ∧
      (∀ i, twistScalar ℂ r (e i) = σ (twist α i))) := by
  by_cases pt : IsPointedTensorCategory (C := C)
  · exact Or.inl pt
  obtain ⟨T⟩ := table_of_nine dim pt
  exact .inr ⟨T.modular,compare T p⟩

end Green
end CatLib.SmallGlobal.Cubic
