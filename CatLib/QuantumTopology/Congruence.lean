/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:21:33 +08:00
-/
module

public import CatLib.QuantumTopology.ModularMatrices
public import CatLib.Modular.DoubledRepresentation
public import CatLib.Modular.Representation.Intertwining
import CatLib.Modular.Representation.Theorems

/-! # Comparing the projective actions and their exact congruence levels (R473–474)

Reversing orientation in the
source exchanges the dual-row and inverse-twist conventions and preserves
every principal congruence subgroup.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Matrix FusionCenter
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (h : r.IsModular k)
local notation "L" => SimpleClass C
local notation "t" => twistScalar k r

variable {A B : GL (SimpleClass C) k}
    (ha : A.val = r.sMatrix k) (hb : B.val = diagonal (fun i : SimpleClass C => (twistScalar k r i)⁻¹))
    (ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k) (hs : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (ht : ρ ModularGroup.T = ProjGenLinGroup.mk B)
/-- The order of a projective twist is already exact for a premodular
category. No modular representation or characteristic assumption is needed. -/
theorem projectiveTwistOrder (hb' : B.val = diagonal t) :
    orderOf (ProjGenLinGroup.mk B) = orderOf (diagonal t) := by
  have e := hb'.trans (matrixTwist k r).symm
  exact ((premodular k r).orderOf_mk_eq_orderOf_twistMatrix k (B := B) e).trans (twistOrder k r)

include h ha hb ρ hs ht

theorem projectiveComparison :
    ρ = (TensorCategory.modularRep k r.θ).comp modularReverse := by
  have hm := (modularCriterion k r).mpr h
  exact hm.eq_modularRep_comp_modularReverse k (A' := A) (B' := B)
    (ha.trans (matrixS k r).symm) (hb.trans (matrixT k r).symm) hs ht

/-- The class of the inverse twist retains the exact order of the positive
diagonal. The unit label rules out a shorter scalar period. -/
theorem projectiveOrder : orderOf (ρ ModularGroup.T) = orderOf (diagonal t) := by
  rw [projectiveComparison k r h ha hb ρ hs ht, MonoidHom.comp_apply, modularReverse_T,
    map_inv, orderOf_inv, ((modularCriterion k r).mpr h).orderOf_modularRep_T k, twistOrder]

/-- The exact level formula for every algebraically closed field of characteristic zero. -/
theorem projectiveCongruence [CharZero k] (n : ℕ) :
    CongruenceSubgroup.Gamma n ≤ ρ.ker ↔ orderOf (diagonal t) ∣ n := by
  have hm := (modularCriterion k r).mpr h
  constructor
  · rw [← projectiveOrder k r h ha hb ρ hs ht]
    exact ModularGroup.orderOf_map_T_dvd_of_Gamma_le_ker ρ
  · intro hn
    rw [projectiveComparison k r h ha hb ρ hs ht]
    rw [← twistOrder k r] at hn
    exact fun _ hg => hm.Gamma_le_ker_modularRep k
      (modularReverse_mem_Gamma (ModularGroup.Gamma_le_Gamma_of_dvd hn hg))

theorem projectiveFinite [CharZero k] : Finite ρ.range := by
  have ht' := ((modularCriterion k r).mpr h).isOfFinOrder_diagonal_twistScalar k
  refine ModularGroup.finite_range_of_Gamma_le_ker ρ ht'.orderOf_pos.ne' ?_
  rw [projectiveCongruence k r h ha hb ρ hs ht, twistOrder]

end CatLib.QuantumTopology
