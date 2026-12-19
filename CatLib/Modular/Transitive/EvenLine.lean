/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:39:59 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenProfile
public import CatLib.Modular.Transitive.FermionCenter

/-! # The extreme weight in an even SU(2) category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2 ClosedSimpleClasses
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C} {k : ℕ} {z : ℂ}
local notation "Iₖ" => Fin (k / 2 + 1)
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "d" => ribbonSimpleDimension r
local notation "S" => r.sMatrix ℂ
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

theorem last_weight (ev : k % 2 = 0) : evenWeight k (Fin.last _) = (0 : Weight k).rev := by
  apply Fin.ext
  simp only [evenWeight,Function.Embedding.coeFn_mk,Fin.val_last,Fin.val_rev,Fin.val_zero]
  omega

theorem last_row (ev : k % 2 = 0) (j : Iₖ) :
    SlTwo.sMatrix k (evenWeight k (Fin.last _)) (evenWeight k j) = qdim k (evenWeight k j) := by
  rw [last_weight ev,sMatrix_reflect,sMatrix_zero_left,
    Even.neg_one_pow (show Even (evenWeight k j).val from ⟨j.val,two_mul _⟩),one_mul]

theorem last_dim (ev : k % 2 = 0) : qdim k (evenWeight k (Fin.last _)) = 1 := by
  have h := last_row ev 0
  rw [show evenWeight k 0 = 0 from Fin.ext (by simp [evenWeight]),sMatrix_zero_right,qdim_zero] at h
  exact h

theorem last_spin {m : ℕ} (level : k = 4*m+2) : twist k (evenWeight k (Fin.last _)) = -1 := by
  have e : (evenWeight k (Fin.last _)).val = k := by
    change 2*(k/2) = k
    omega
  rw [twist,e]
  have n : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
  rw [show (Real.pi:ℂ)*Complex.I*((k:ℂ)*(k+2))/(2*(k+2)) =
      (m:ℂ)* (2*Real.pi*Complex.I) + Real.pi*Complex.I by
      field_simp
      rw [level]
      push_cast
      ring, Complex.exp_add_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]

end EvenRows

namespace Profile
variable (P : Profile r k z)
include P

omit [Fintype (SimpleClass C)] in
theorem last_fp (ev : k % 2 = 0) : fusionFPDim ℂ (P.label (Fin.last _)).rep = 1 := by
  rw [← categoryTable_fpDim ℂ P.label,P.table,evenTable_fpDim,EvenRows.last_dim ev]

omit [Fintype (SimpleClass C)] in
theorem last_dim (ev : k % 2 = 0) : d (P.label (Fin.last _)) = 1 := by
  rw [P.dim,EvenRows.last_dim ev,Complex.ofReal_one,map_one]

theorem center (ev : k % 2 = 0) (big : 2 ≤ k) (i : Iₖ) :
    P.label i ∈ Z ↔ i = 0 ∨ i = Fin.last _ := by
  refine ⟨EvenRows.ends P.order big P.dimension P.link i,?_⟩
  rintro (rfl|rfl)
  · rw [P.unit]
    exact (Z).unit
  apply EvenRows.transparent (r := r) (P.last_fp ev)
  intro l
  obtain ⟨j,rfl⟩ := P.label.surjective l
  rw [P.matrix,EvenRows.last_row ev,P.last_dim ev,one_mul,P.dim]

end Profile
end CatLib.Transitive
