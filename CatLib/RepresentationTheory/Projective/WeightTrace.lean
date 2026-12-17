/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:05:45 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightScalar

/-! # A trace test on the fixed cosets

If x is regular against K then an implementer of x has nonzero identity
coefficient. Indeed, multiplying its inverse's conjugacy sum by the
implementer gives the sum of commutators with x. Every fixed coset
contributes one and every other coset contributes zero.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

namespace Implements
variable {M : WeightModel G A χ D} {x y : E} {u v : Dˣ}

variable [Finite E]

theorem trace_ne (i : M.Implements K x u) (w : InvariantWeight G A χ) (kg : K ≤ G)
    (full : NoRegularCosets K A χ) (ord : (Nat.card G : k) ≠ 0)
    (hx : x ∈ G) (reg : RegularOver K A χ x) : M.τ u ≠ 0 := by
  let := Fintype.ofFinite K
  let S : Subgroup E :=
    { carrier := {t | t ∈ K ∧ ⁅t,x⁆ ∈ A}
      one_mem' := ⟨K.one_mem, by rw [commutatorElement_one_left]; exact A.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ax⟩ ⟨hb, bx⟩
        refine ⟨K.mul_mem ha hb, ?_⟩
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact A.mul_mem (w.conj_mem (kg ha) bx) ax
      inv_mem' := by
        rintro a ⟨ha, ax⟩
        refine ⟨K.inv_mem ha, ?_⟩
        have eq : ⁅a⁻¹,x⁆ = conj a⁻¹ ⁅a,x⁆⁻¹ := by
          rw [conj_apply, commutatorElement_def, commutatorElement_def]; group
        rw [eq]
        exact w.conj_mem (G.inv_mem (kg ha)) (A.inv_mem ax) }
  have sk : S ≤ K := fun _ h => h.1
  have calc_sum : M.τ ((u : D) * M.avg K (↑u⁻¹ : D)) = (Nat.card S : k) • (1 : k) := by
    unfold WeightModel.avg
    rw [Finset.mul_sum, map_sum]
    have eq (t : K) : (u : D) * (M.ρ t.val * ↑u⁻¹ * M.ρ t.val⁻¹) = M.ρ ⁅x,t.val⁆ := by
      rw [← mul_assoc, ← mul_assoc, i.act _ t.property, mul_assoc _ (u : D),
        Units.mul_inv, mul_one, ← M.mul (g := conj x t.val)
          (G.mul_mem (G.mul_mem hx (kg t.property)) (G.inv_mem hx))
          (G.inv_mem (kg t.property))]
      rfl
    simp only [eq]
    apply sum_on (k := k) sk
    · intro t ht
      have mem : ⁅t.val,x⁆ ∈ A := ht.2
      rw [← commutatorElement_inv, M.scalar (A.inv_mem mem), w.inv mem,
        reg t.val t.property mem, inv_one, Units.val_one, one_smul, M.unit]
    · intro t ht
      have ne : ⁅x,t.val⁆ ∉ A := by
        intro h
        exact ht ⟨t.property, by rw [← commutatorElement_inv]; exact A.inv_mem h⟩
      exact M.vanish (G.commutator_le_self (commutator_mem_commutator hx (kg t.property))) ne
  intro zero
  rw [M.avg_eq kg full i.inv, mul_smul_comm, mul_smul_comm, mul_one, map_smul,
    map_smul, zero, smul_zero, smul_zero, smul_eq_mul, mul_one] at calc_sum
  exact card_ne (sk.trans kg) ord calc_sum.symm

omit [Finite E] in
/-- A commuting projective pair already commutes when the first
implementer has nonzero identity coefficient. -/
theorem commute_of_trace (i : M.Implements K x u) (j : M.Implements K y v)
    (w : InvariantWeight G A χ) (kg : K ≤ G) (hy : y ∈ G) (ne : M.τ u ≠ 0)
    {c : k} (eq : (u : D) * v = c • ((v : D) * u)) : Commute (u : D) (v : D) := by
  have h : (u : D) = c • (M.ρ y * u * M.ρ y⁻¹) := by
    apply v.isUnit.mul_left_inj.mp
    rw [smul_mul_assoc, ← j.on_space hy kg i.mem, eq]
  have scal := congrArg M.τ h
  rw [map_smul, M.trace_conj w hy (M.mono kg i.mem), smul_eq_mul] at scal
  have e : c = 1 := mul_right_cancel₀ ne (scal.symm.trans (one_mul _).symm)
  exact eq.trans (by rw [e, one_smul])

end Implements

end WeightModel
end CatLib.ProjectiveRep
