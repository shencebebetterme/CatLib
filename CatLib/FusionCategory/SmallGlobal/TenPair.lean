/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:50:34 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenSplitting
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.Pointed.CategoricalDimension

/-! # Two Fibonacci factors and a pointed remainder -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical goldenRatio IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "R" => Real.sqrt 5
local notation "A" => ((5 + Real.sqrt 5)/2)


theorem second_factor {k : ℤ} (alt : k = 1 ∨ k = 2)
    (size : fusionGlobalFPDim (C := C) ℂ = k*A)
    (τ : ℂ ≃+* ℂ) (anti : τ (R:ℂ) = -(R:ℂ))
    (coord : ∀ x : ℂ, x ∈ ℚ⟮(R:ℂ)⟯ → IsIntegral ℤ x →
      Nonempty (QuadraticCharacter.IntegerCoordinates 5 x (τ x))) :
    ∃ T : ClosedSimpleClasses ℂ C, GoldenFactor T ∧ T.centralizer.fpDim = k := by
  have val : (fusionGlobalFPDim (C := C) ℂ:ℂ) = k*((5+(R:ℂ))/2) := by exact_mod_cast size
  have trans : τ (fusionGlobalFPDim (C := C) ℂ:ℂ) = k*((5-(R:ℂ))/2) := by
    rw [val,map_mul,map_intCast,map_div₀,map_add,map_ofNat,map_ofNat,anti,sub_eq_add_neg]
  have move : τ (fusionGlobalFPDim (C := C) ℂ:ℂ) ≠ (fusionGlobalFPDim (C := C) ℂ:ℂ) := by
    rw [trans,val]
    have nz : (k:ℂ) ≠ 0 := by rcases alt with rfl|rfl <;> norm_num
    intro h
    have z : (R:ℂ) = 0 := by linear_combination -(mul_left_cancel₀ nz h)
    exact (Complex.ofReal_ne_zero.mpr (by positivity : R ≠ 0)) z
  have le : K ≤ ℚ⟮(R:ℂ)⟯ := by
    apply adjoin_simple_le_iff.mpr
    rw [val]
    exact mul_mem (_root_.intCast_mem _ _) (div_mem (add_mem (by norm_num)
      (mem_adjoin_simple_self ℚ _)) (by norm_num))
  have mass : ((5*k:ℤ):ℂ) = (fusionGlobalFPDim (C := C) ℂ:ℂ) + τ (fusionGlobalFPDim (C := C) ℂ:ℂ) := by
    rw [trans,val];push_cast;ring
  have sm : ((5*k:ℤ):ℝ) - fusionGlobalFPDim (C := C) ℂ < 4 := by
    have lo : 2 < R := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
    rw [size]
    rcases alt with rfl|rfl <;> push_cast <;> linarith
  obtain ⟨i,di⟩ := golden_of_trace τ move (fun x h => coord _ (le h)) mass sm (.inl (by omega))
  obtain ⟨T,dT,nd,rank,form⟩ := Fibonacci.golden_factor i di
  refine ⟨T,⟨dT,nd,rank,form⟩,?_⟩
  have h := T.fpDim_mul_centralizer_of_nondegenerate nd
  rw [dT,size,mul_comm (k:ℝ)] at h
  exact mul_left_cancel₀ (show A ≠ 0 by positivity) h

/-- The rank bound rules out a trivial remainder after the two splittings. -/
theorem ten_pair (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ S : ClosedSimpleClasses ℂ C, GoldenFactor S ∧
      letI := BraidedFusionCategory.ofExisting ℂ S.centralizer.Category
      letI := SimpleClass.fintype ℂ S.centralizer.Category
      ∃ T : ClosedSimpleClasses ℂ S.centralizer.Category, GoldenFactor T ∧
        T.centralizer.fpDim = 2 ∧ IsPointedTensorCategory (C := T.centralizer.Category) ∧
        Nat.card (SimpleClass T.centralizer.Category) = 2 := by
  obtain ⟨S,k,h,alt,size,τ,anti,coord⟩ := ten_first P hs dim nw
  refine ⟨S,h,?_⟩
  let := BraidedFusionCategory.ofExisting ℂ S.centralizer.Category
  let := SimpleClass.fintype ℂ S.centralizer.Category
  obtain ⟨T,t,val⟩ := second_factor (C := S.centralizer.Category) alt size τ anti coord
  let := SimpleClass.fintype ℂ T.centralizer.Category
  have rank := ten_rank P hs dim nw
  rw [← Nat.card_eq_fintype_card,h.card,t.card,Nat.card_eq_fintype_card] at rank
  have lo : 2 ≤ (Fintype.card (SimpleClass T.centralizer.Category):ℝ) :=
    by exact_mod_cast (show 2 ≤ Fintype.card (SimpleClass T.centralizer.Category) by omega)
  have up : (Fintype.card (SimpleClass T.centralizer.Category):ℝ) ≤ (k:ℝ) :=
    (rank_le_globalFPDim ℂ).trans_eq val
  have two : T.centralizer.fpDim = 2 := by
    rw [val]
    rcases alt with rfl|rfl <;> norm_num at up ⊢
    linarith
  have card : (Fintype.card (SimpleClass T.centralizer.Category):ℝ) = 2 :=
    le_antisymm ((rank_le_globalFPDim ℂ).trans_eq two) lo
  exact ⟨T,t,two,(pointed_iff_globalFPDim_eq_rank ℂ).mpr (two.trans card.symm),
    by rw [Nat.card_eq_fintype_card];exact_mod_cast card⟩

end CatLib.SmallGlobal
