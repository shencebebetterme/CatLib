/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:56:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarActors

/-! # Removing scalar actors from the divisibility problem

The contribution of the entire scalar subcategory to the diagonal sum
can be divided out using the intrinsic Lagrange theorem. Only actors
with a return to x and another possible output remain.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => simpleDimension C
local notation "M" => signedCoefficient C
local notation "I" => SimpleClass C
local notation "δ" => fusionDualClass (C := C) ℂ

namespace Tower

/-- A nonzero diagonal entry with at least one additional output. -/
def Branch (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (x a : SimpleClass C) : Prop :=
  signedCoefficient C a x x ≠ 0 ∧
    ∃ j, j ≠ x ∧ (fusionBasedRingData (C := C) ℂ).Occurs a x j

theorem scalar_ratio (x : I)
    (h : ∀ a, Branch C x a → IsIntegral ℤ ((M a x x : ℂ) * (d a / d x))) :
    IsIntegral ℤ ((scalarActors C x).categoricalDim / d x) := by
  let S := scalarActors C x
  let f (a : I) := (M a x x : ℂ) * d a
  have other : IsIntegral ℤ ((∑ a ∈ Finset.univ.filter (fun a => ¬ S.mem a), f a) / d x) := by
    rw [Finset.sum_div]
    apply IsIntegral.sum
    intro a ha
    dsimp only [f]
    rw [mul_div_assoc]
    by_cases z : M a x x = 0
    · rw [z,Int.cast_zero,zero_mul]
      exact isIntegral_zero
    by_cases g : ActsByCopies C x a
    · have n : ¬ ActsByCopies C x (δ a) := fun e => (Finset.mem_filter.mp ha).2 ⟨g,e⟩
      unfold ActsByCopies at n
      push Not at n
      obtain ⟨j,hj,ne⟩ := n
      have q := h (δ a) ⟨by rwa [signed_transpose],j,ne,hj⟩
      rwa [signed_transpose,simpleDimension_dual] at q
    unfold ActsByCopies at g
    push Not at g
    obtain ⟨j,hj,ne⟩ := g
    exact h a ⟨z,j,ne,hj⟩
  have total : IsIntegral ℤ ((∑ a, f a) / d x) := by
    rw [show ∑ a, f a = d x ^ 2 from sum_diagonal C x,sq,
      mul_div_cancel_right₀ _ ((signed_weights C).nonzero x)]
    exact dim_integral C x
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ S.mem f,add_div] at total
  have r := total.sub other
  rw [add_sub_cancel_right] at r
  rwa [← scalar_mass C x]

theorem global_of_branches (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (h : ∀ a, Branch C x a → IsIntegral ℤ ((M a x x : ℂ) * (d a / d x))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  let S := scalarActors C x
  let := SimpleClass.fintype ℂ S.Category
  have nz : S.categoricalDim ≠ 0 := by
    rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero ℂ _
  have t : IsIntegral ℤ (S.categoricalDim / d x) := scalar_ratio x h
  have r := (S.globalIndex_isIntegral s).mul t
  rw [div_mul_div_cancel₀ nz] at r
  rw [norm_eq C s,← div_pow]
  exact r.pow 2

theorem of_branch_reach (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (h : ∀ a, Branch C x a → Reachable C x a) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  global_of_branches s x fun a ha => (isIntegral_intCast _).mul (ratio C x a (h a ha))

end Tower

open Tower

/-- Only the actors that both preserve and branch away from x require
a reachability test. The other labels are unrestricted. -/
theorem divisibility_of_branch_reach
    (h : ∀ x a : I, Branch C x a → Reachable C x a) : Divisibility C := by
  intro s X _ u
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s (SimpleClass.of X)) u]
  exact of_branch_reach s _ (h _)

end CatLib.Frobenius
