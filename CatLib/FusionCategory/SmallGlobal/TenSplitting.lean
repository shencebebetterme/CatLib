/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:49:13 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.GoldenGrading
public import CatLib.FusionCategory.Fibonacci.GoldenFactor
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.FusionCategory.Deligne.BraidedFactorization

/-! # Successive Fibonacci factors at categorical dimension ten -/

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

structure GoldenFactor (S : ClosedSimpleClasses ℂ C) : Prop where
  size : S.fpDim = A
  nd : IsMugerNondegenerate S.Category
  rank : Nat.card (SimpleClass S.Category) = 2
  form : ∀ p : PivotalStructure S.Category, Fibonacci.IsForm p

theorem GoldenFactor.exact {S : ClosedSimpleClasses ℂ C} (h : GoldenFactor S) :
    S.ExactFactorization S.centralizer :=
  (exactFactorization_iff_dim ..).mpr
    ⟨fun i hi hj => (show (S ⊓ S.centralizer).mem i from ⟨hi,hj⟩) |>
      fun w => (show (trivial ℂ (C := C)).mem i from
        (S.nondegenerate_iff_inf_centralizer.mp h.nd) ▸ w),
      S.fpDim_mul_centralizer_of_nondegenerate h.nd⟩

theorem GoldenFactor.product {S : ClosedSimpleClasses ℂ C} (h : GoldenFactor S) :
    Nonempty (LinearBraidedEquivalence ℂ (FusionProduct ℂ S.Category S.centralizer.Category) C) :=
  ⟨h.exact.braidedEquivalence S.le_centralizer_centralizer⟩

theorem GoldenFactor.card {S : ClosedSimpleClasses ℂ C} (h : GoldenFactor S) :
    Nat.card (SimpleClass C) = 2 * Nat.card (SimpleClass S.centralizer.Category) := by
  rw [← Nat.card_congr (S.multiplicationEquiv h.nd),Nat.card_prod,h.rank]

variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include hs dim nw

theorem ten_first :
    ∃ (S : ClosedSimpleClasses ℂ C) (k : ℤ), GoldenFactor S ∧ (k=1 ∨ k=2) ∧
      S.centralizer.fpDim = k*A ∧ ∃ τ : ℂ ≃+* ℂ, τ (R:ℂ) = -(R:ℂ) ∧
      ∀ x : ℂ, x ∈ ℚ⟮(R:ℂ)⟯ → IsIntegral ℤ x →
        Nonempty (QuadraticCharacter.IntegerCoordinates 5 x (τ x)) := by
  obtain ⟨τ,k,move,alt,fp,mass,coord⟩ := ten_mass P hs dim nw
  have low : 11/5 < R := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  have short : ((15*k:ℤ):ℝ) - fusionGlobalFPDim (C := C) ℂ < 4 := by
    rw [fp]
    rcases alt with rfl|rfl <;> push_cast <;> linarith
  obtain ⟨i,di⟩ := golden_of_trace τ move coord (n := 15*k) (by push_cast;exact mass) short
    (.inr ⟨by omega,ten_rank P hs dim nw⟩)
  obtain ⟨S,size,nd,rank,form⟩ := Fibonacci.golden_factor i di
  have val : (fusionGlobalFPDim (C := C) ℂ:ℂ) = 5*k*(3+(R:ℂ))/2 := by exact_mod_cast fp
  refine ⟨S,k,⟨size,nd,rank,form⟩,alt,?_,τ,?_,fun x hx => coord _ ?_⟩
  · have prod := S.fpDim_mul_centralizer_of_nondegenerate nd
    rw [size,fp] at prod
    apply mul_left_cancel₀ (show A ≠ 0 by positivity)
    linear_combination prod - (k:ℝ)/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  · rw [val,map_div₀,map_mul,map_add,map_mul,map_intCast,map_ofNat,map_ofNat,map_ofNat] at mass
    rcases alt with rfl|rfl <;> norm_num at mass
    · linear_combination -2/5 * mass
    · linear_combination -1/5 * mass
  · apply (show ℚ⟮(R:ℂ)⟯ ≤ K from adjoin_simple_le_iff.mpr ?_) hx
    have eq : (R:ℂ) = 2 * (fusionGlobalFPDim (C := C) ℂ:ℂ) / (5*k) - 3 := by
      rw [val]
      rcases alt with rfl|rfl <;> push_cast <;> ring
    rw [eq]
    exact sub_mem (div_mem (mul_mem (by norm_num) (mem_adjoin_simple_self ℚ _))
      (mul_mem (by norm_num) (_root_.intCast_mem _ _))) (by norm_num)

end CatLib.SmallGlobal
