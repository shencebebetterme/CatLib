/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:41:20 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryCochain
public import CatLib.GroupTheory.AssociatorNormalization
import Mathlib.Tactic.LinearCombination

/-! # Unitary representatives for finite groups

Average log|ω(a,b,c)| over c. The pentagon identifies the coboundary of
the negative average with log|ω|. The resulting gauge has positive real
values and preserves normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

theorem logModulus_div (u v : ℂˣ) : logModulus (u/v) = logModulus u - logModulus v := by
  rw [eq_sub_iff_add_eq,← logModulus_mul,div_mul_cancel]

namespace IsAssociatorCocycle
variable {G : Type*} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω)

/-- m(a,b) = |G|⁻¹ ∑_c log|ω(a,b,c)|. -/
def logMean (ω : G → G → G → ℂˣ) (a b : G) : ℝ :=
  (∑ c, logModulus (ω a b c)) / Fintype.card G

include h

/-- The inhomogeneous differential satisfies δ(-m) = log|ω|. -/
theorem logMean_coboundary (a b c : G) :
    logMean ω (a*b) c + logMean ω a b =
      logModulus (ω a b c) + logMean ω a (b*c) + logMean ω b c := by
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset G) = Finset.univ)
    (fun d _ => congrArg logModulus (h a b c d))
  have perm := Equiv.sum_comp (Equiv.mulLeft c) (fun d => logModulus (ω a b d))
  simp only [Equiv.coe_mulLeft] at perm
  simp only [logModulus_mul,Finset.sum_add_distrib,perm,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at eq
  unfold logMean
  have nz : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  linear_combination eq

/-- A normalized complex cocycle on a finite group is cohomologous to a
normalized U(1)-valued cocycle via j(a,b) = exp(-m(a,b)). -/
theorem exists_unitary (n : IsNormalizedAssociator ω) :
    ∃ η, IsAssociatorCocycle η ∧ IsNormalizedAssociator η ∧ IsUnitaryAssociator η ∧
      AssociatorCohomologous ω η := by
  let j (a b : G) := positiveUnit (-logMean ω a b)
  let η (a b c : G) := ω a b c / associatorCoboundary j a b c
  have coc : IsAssociatorCocycle η := by
    intro a b c d
    simp only [η,div_mul_div_comm,h a b c d,associatorCoboundary_isCocycle j a b c d]
  refine ⟨η,coc,coc.normalized_of_middle ?_,?_,j,fun a b c => (div_mul_cancel _ _).symm⟩
  · intro a b
    have eq : j 1 b = j a 1 := by simp [j,logMean,n.left,n.middle,logModulus]
    change ω a 1 b / associatorCoboundary j a 1 b = 1
    rw [n.middle,associatorCoboundary,eq,one_mul,mul_one,mul_comm,div_self',div_one]
  · intro a b c
    apply (logModulus_zero_iff _).mp
    simp only [η,associatorCoboundary,j,logModulus_div,logModulus_mul,logModulus_positiveUnit]
    linear_combination -h.logMean_coboundary a b c

end IsAssociatorCocycle
end CatLib
