/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:41:27 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SchurWeights

/-! # The atoms of intrinsic weight form a fusion-closed set

Under dual Schur positivity, if two weights attain their lower bounds
then so does every summand of their product. The normalized Perron
state attains the operator norm on both input atoms, hence on their
product. Nonnegativity excludes any loss on a summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "d" => P.fusionBasis.dimension
local notation "w" => P.weight

def standardAtoms := {i | d i = w i}

theorem standard_basis : P.standard.fusionBasis.basis = P.fusionBasis.basis := by
  apply DFunLike.ext
  intro i
  exact (P.standard.atomBasis_apply i).trans ((P.standard_atom i).trans (P.atomBasis_apply i).symm)

theorem standard_coeff (i j k : I) :
    P.standard.fusionBasis.coeff i j k = P.fusionBasis.coeff i j k := by
  rw [FusionAlgebraBasis.coeff,P.standard_basis,FusionAlgebraBasis.coeff]

theorem standard_kernel (i j k : I) : 0 < P.standard.kernel i j k ↔ 0 < P.kernel i j k := by
  rw [P.standard.kernel_pos_iff,P.kernel_pos_iff,P.standard_coeff]

theorem standardAtoms_unit : P.unit ∈ P.standardAtoms := by
  change d P.unit = _
  rw [P.weight_unit,P.fusionBasis.dimension_eq]
  exact P.fusionBasis.fpWeights.unit

theorem standardAtoms_dual {i : I} (h : i ∈ P.standardAtoms) : P.dual i ∈ P.standardAtoms := by
  change d (P.fusionBasis.dual i) = w (P.dual i)
  rw [P.fusionBasis.dimension_dual,P.weight_dual]
  exact h

theorem atom_mul (i j : I) : P.atom i * P.atom j =
    ∑ k, (P.fusionBasis.coeff i j k : ℂ) • P.atom k := by
  simpa only [show ∀ l, P.fusionBasis.basis l = P.atom l from P.atomBasis_apply]
    using P.fusionBasis.expand i j

variable {P} [FiniteDimensional ℂ A]
namespace DualSchur
variable (h : P.DualSchur)
include h

theorem standardAtoms_closed : P.FusionSupport P.standardAtoms := by
  obtain ⟨v,hv,t⟩ := P.perron_state h
  have eig (i : I) (hi : i ∈ P.standardAtoms) : P.atom i * v = (d i : ℂ) • v := by
    rw [← P.atom_op]
    apply P.trace_positive.state_eigen hv
    rw [t,P.atom_op,← show d i = w i from hi,sq,mul_div_cancel_right₀ _ (P.dim_pos _).ne']
  refine ⟨P.standardAtoms_unit,fun _ hi => P.standardAtoms_dual hi,?_⟩
  intro i j k hi hj hk
  have eq : ∑ l, P.fusionBasis.coeff i j l * (d l ^ 2 / w l) = d i * d j := by
    apply Complex.ofReal_injective
    calc
      _ = P.trace (v * star v * (P.atom i * P.atom j)) := by
        rw [P.atom_mul,mul_sum,map_sum,Complex.ofReal_sum]
        exact sum_congr rfl fun l _ => by rw [mul_smul_comm,map_smul,smul_eq_mul,t,Complex.ofReal_mul]
      _ = _ := by
        rw [P.trace_positive.1,← mul_assoc,mul_assoc (P.atom i),eig j hj,
          mul_smul_comm,eig i hi,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hv,
          smul_eq_mul,smul_eq_mul,mul_one,Complex.ofReal_mul,mul_comm]
  rw [P.fusionBasis.dimension_mul] at eq
  have le (l : I) (_ : l ∈ univ) :
      P.fusionBasis.coeff i j l * (d l ^ 2 / w l) ≤ P.fusionBasis.coeff i j l * d l := by
    apply mul_le_mul_of_nonneg_left _ (P.fusionBasis.coeff_nonneg _ _ _)
    rw [div_le_iff₀ (P.weight_pos l),sq]
    exact mul_le_mul_of_nonneg_left (h.dimension_le l) (P.dim_pos l).le
  have z := mul_left_cancel₀ ((P.kernel_pos_iff i j k).mp hk).ne'
    ((sum_eq_sum_iff_of_le le).mp eq k (mem_univ _))
  rw [div_eq_iff (P.weight_pos k).ne',sq] at z
  exact mul_left_cancel₀ (P.dim_pos k).ne' z

theorem standard_closed : P.standard.FusionSupport P.standardAtoms where
  unit := P.standardAtoms_unit
  dual := fun _ hi => P.standardAtoms_dual hi
  product := fun i j k hi hj hk => h.standardAtoms_closed.product hi hj ((P.standard_kernel i j k).mp hk)

end DualSchur
end CatLib.FusionBialgebra
