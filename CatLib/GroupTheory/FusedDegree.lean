/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:19:17 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Index

/-! # A lower bound for permutation degree from a fused subgroup

If all nonidentity elements of a subgroup are conjugate in the ambient
group, they have equally many fixed points. The orbit counting formula
then makes the number of moved points divisible by the subgroup order.
-/

public section
namespace CatLib
open MulAction

variable {G U X : Type*} [Group G] [Group U] [MulAction G X] [Finite U] [Finite X]

/-- The number of fixed points is a class function. -/
theorem fixed_card_conj (X : Type*) [MulAction G X] {a b : G} (h : IsConj a b) :
    Nat.card (fixedBy X a) = Nat.card (fixedBy X b) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm g) (fun x => ?_)
  change a • x = x ↔ (g*a*g⁻¹) • g • x = g • x
  rw [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff]

/-- A nontrivial action of a subgroup whose nonidentity elements are
conjugate has degree at least the order of this subgroup. -/
theorem card_le_of_fused (f : U →* G) (t : U)
    (fused : ∀ u : U, u ≠ 1 → IsConj (f u) (f t))
    (moves : ∃ x : X, f t • x ≠ x) : Nat.card U ≤ Nat.card X := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite X
  let : MulAction U X := MulAction.compHom X f
  let := Fintype.ofFinite (orbitRel.Quotient U X)
  let h : ∀ u : U, Fintype (fixedBy X u) := fun u => Fintype.ofFinite _
  let j := Nat.card (fixedBy X (f t))
  have lt : j < Nat.card X := by
    obtain ⟨x,hx⟩ := moves
    unfold j
    let := Fintype.ofFinite (fixedBy X (f t))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun sur => by obtain ⟨y,rfl⟩ := sur x; exact hx y.property)
  have eq (u : U) : Fintype.card (fixedBy X u) =
      (if u = 1 then Nat.card X - j else 0) + j := by
    rw [← Nat.card_eq_fintype_card]
    by_cases e : u = 1
    · rw [e, ite_eq_left rfl, Nat.sub_add_cancel lt.le]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : X => one_smul U x))
    · rw [ite_eq_right e, zero_add]
      exact fixed_card_conj (G := G) (a := f u) (b := f t) X (fused u e)
  have dvd : Nat.card U ∣ Nat.card X - j + Nat.card U * j := by
    have total := sum_card_fixedBy_eq_card_orbits_mul_card_group U X
    simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at total
    rw [total]
    exact dvd_mul_left _ _
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    ((Nat.dvd_add_left (dvd_mul_right _ _)).mp dvd)).trans (Nat.sub_le _ _)

end CatLib
