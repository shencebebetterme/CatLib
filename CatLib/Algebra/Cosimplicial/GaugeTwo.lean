/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:30:31 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.GaugeOne

/-! # Preservation of two-cocycles by the even-left action

Only the separations of disjoint intervals are used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}}

private theorem two_word {G : Type*} [Group G] (a0 a1 a2 a3 k01 k02 k03 k12 k13 k23 : G)
    (e : a0 * a2 = a3 * a1) (p : Commute k23 a0) (q : Commute k01 k13)
    (r : Commute k01 a3) (s : Commute k01 k23) (t : Commute k01 k03) :
    k01 * k03 * a0 * k02⁻¹ * (k02 * k23 * a2 * k12⁻¹) =
      k03 * k23 * a3 * k13⁻¹ * (k01 * k13 * a1 * k12⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [p.symm.left_comm, q.inv_right.symm.left_comm, inv_mul_cancel_left, r.symm.left_comm,
    s.symm.left_comm, t.symm.left_comm, ← mul_assoc a0, e, mul_assoc]

theorem gauge_two (h : GroupCommutativeTo 1 A) {a b : A.obj ⦋2⦌}
    (e : Cycle A a) (g : Gauge A a b) : Cycle A b := by
  obtain ⟨c,hc⟩ := g
  change A.δ (n := 1) 0 c * (A.δ 2 c * 1) * a = b * (A.δ 1 c * 1) at hc
  simp only [mul_one] at hc
  rw [eq_mul_inv_iff_mul_eq.mpr hc.symm, cycle_two_iff]
  have e01 : A.δ 1 (A.δ 0 c) = A.δ 0 (A.δ 0 c) := swap c 0 0 le_rfl
  have e02 : A.δ 2 (A.δ 0 c) = A.δ 0 (A.δ 1 c) := swap c 0 1 (by decide)
  have e03 : A.δ 3 (A.δ 0 c) = A.δ 0 (A.δ 2 c) := swap c 0 2 (by decide)
  have e12 : A.δ 2 (A.δ 1 c) = A.δ 1 (A.δ 1 c) := swap c 1 1 le_rfl
  have e13 : A.δ 3 (A.δ 1 c) = A.δ 1 (A.δ 2 c) := swap c 1 2 (by decide)
  have e23 : A.δ 3 (A.δ 2 c) = A.δ 2 (A.δ 2 c) := swap c 2 2 le_rfl
  simp only [map_mul, map_inv, e01, e02, e03, e12, e13, e23]
  exact two_word _ _ _ _ _ _ _ _ _ _ ((cycle_two_iff A a).mp e)
    (commute_double c a h 2 2 0 (linked_one_iff.mpr (Or.inl (by decide))))
    (commute_doubles c h 0 0 1 2 (linked_one_iff.mpr (Or.inr (by decide))))
    (commute_double c a h 0 0 3 (linked_one_iff.mpr (Or.inr (by decide))))
    (commute_doubles c h 0 0 2 2 (linked_one_iff.mpr (Or.inr (by decide))))
    (commute_doubles c h 0 0 0 2 (linked_one_iff.mpr (Or.inr (by decide))))

end CatLib.Cosimplicial
