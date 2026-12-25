/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:31:24 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.GaugeTwo

/-! # Preservation of three-cocycles by the even-left action

The pentagon has ten subexpressions with two omitted vertices. Each
interchange in the proof places one image in a gap in the other.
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

private theorem three_word {G : Type*} [Group G]
    (a0 a1 a2 a3 a4 k01 k02 k03 k04 k12 k13 k14 k23 k24 k34 : G)
    (e : a0 * a2 * a4 = a3 * a1)
    (h0 : Commute k04 k02)
    (h1 : Commute k04 k23)
    (h2 : Commute k04 a2)
    (h3 : Commute k04 k12)
    (h4 : Commute k04 k24)
    (h5 : Commute k23 a0)
    (h6 : Commute k12 a4)
    (h7 : Commute k34 k01)
    (h8 : Commute k34 k13)
    (h9 : Commute k34 a1)
    (h10 : Commute k34 k12)
    (h11 : Commute k34 k14)
    (h12 : Commute k01 k13)
    (h13 : Commute k01 a3)
    (h14 : Commute k01 k23)
    (h15 : Commute k01 k03) :
    k01 * k03 * a0 * (k04 * k02)⁻¹ * (k02 * k23 * a2 * (k24 * k12)⁻¹) *
      (k04 * k24 * a4 * (k34 * k14)⁻¹) =
    k03 * k23 * a3 * (k34 * k13)⁻¹ * (k01 * k13 * a1 * (k14 * k12)⁻¹) := by
  simp only [mul_inv_rev, mul_assoc]
  rw [h0.inv_left.left_comm, inv_mul_cancel_left, h1.inv_left.left_comm, h2.inv_left.left_comm,
    h3.inv_left.inv_right.left_comm, h4.inv_left.inv_right.left_comm, inv_mul_cancel_left,
    inv_mul_cancel_left, h5.symm.left_comm, h6.inv_left.left_comm]
  rw [h7.inv_left.left_comm, h8.inv_left.left_comm, h9.inv_left.left_comm,
    h10.inv_left.inv_right.left_comm, h11.inv_left.inv_right.eq, h12.inv_right.symm.left_comm,
    inv_mul_cancel_left, h13.symm.left_comm, h14.symm.left_comm, h15.symm.left_comm]
  rw [← mul_assoc a0, ← mul_assoc (a0 * a2), e, mul_assoc]

theorem gauge_three (h : GroupCommutativeTo 2 A) {a b : A.obj ⦋3⦌}
    (e : Cycle A a) (g : Gauge A a b) : Cycle A b := by
  obtain ⟨c,hc⟩ := g
  change A.δ (n := 2) 0 c * (A.δ 2 c * 1) * a = b * (A.δ 3 c * (A.δ 1 c * 1)) at hc
  simp only [mul_one] at hc
  rw [eq_mul_inv_iff_mul_eq.mpr hc.symm, cycle_three_iff]
  have e01 : A.δ 1 (A.δ 0 c) = A.δ 0 (A.δ 0 c) := swap c 0 0 le_rfl
  have e02 : A.δ 2 (A.δ 0 c) = A.δ 0 (A.δ 1 c) := swap c 0 1 (by decide)
  have e03 : A.δ 3 (A.δ 0 c) = A.δ 0 (A.δ 2 c) := swap c 0 2 (by decide)
  have e04 : A.δ 4 (A.δ 0 c) = A.δ 0 (A.δ 3 c) := swap c 0 3 (by decide)
  have e12 : A.δ 2 (A.δ 1 c) = A.δ 1 (A.δ 1 c) := swap c 1 1 le_rfl
  have e13 : A.δ 3 (A.δ 1 c) = A.δ 1 (A.δ 2 c) := swap c 1 2 (by decide)
  have e14 : A.δ 4 (A.δ 1 c) = A.δ 1 (A.δ 3 c) := swap c 1 3 (by decide)
  have e23 : A.δ 3 (A.δ 2 c) = A.δ 2 (A.δ 2 c) := swap c 2 2 le_rfl
  have e24 : A.δ 4 (A.δ 2 c) = A.δ 2 (A.δ 3 c) := swap c 2 3 (by decide)
  have e34 : A.δ 4 (A.δ 3 c) = A.δ 3 (A.δ 3 c) := swap c 3 3 le_rfl
  simp only [map_mul, map_inv, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34]
  exact three_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((cycle_three_iff A a).mp e)
    (commute_doubles c h 0 3 0 1
      (Linked.symm (linked_gap 1 3 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 3 2 2
      (Linked.symm (linked_gap 1 4 (by decide) (by decide) (by decide))))
    (commute_double c a h 0 3 2
      (Linked.symm (linked_gap 1 3 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 3 1 1
      (Linked.symm (linked_gap 0 3 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 3 2 3
      (Linked.symm (linked_gap 1 3 (by decide) (by decide) (by decide))))
    (commute_double c a h 2 2 0
      (linked_gap 1 4 (by decide) (by decide) (by decide)))
    (commute_double c a h 1 1 4
      (linked_gap 0 3 (by decide) (by decide) (by decide)))
    (commute_doubles c h 3 3 0 0
      (Linked.symm (linked_gap 0 2 (by decide) (by decide) (by decide))))
    (commute_doubles c h 3 3 1 2
      (Linked.symm (linked_gap 0 2 (by decide) (by decide) (by decide))))
    (commute_double c a h 3 3 1
      (Linked.symm (linked_gap 0 2 (by decide) (by decide) (by decide))))
    (commute_doubles c h 3 3 1 1
      (Linked.symm (linked_gap 0 3 (by decide) (by decide) (by decide))))
    (commute_doubles c h 3 3 1 3
      (Linked.symm (linked_gap 0 2 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 0 1 2
      (Linked.symm (linked_gap 2 4 (by decide) (by decide) (by decide))))
    (commute_double c a h 0 0 3
      (Linked.symm (linked_gap 2 4 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 0 2 2
      (Linked.symm (linked_gap 1 4 (by decide) (by decide) (by decide))))
    (commute_doubles c h 0 0 0 2
      (Linked.symm (linked_gap 2 4 (by decide) (by decide) (by decide))))

end CatLib.Cosimplicial
