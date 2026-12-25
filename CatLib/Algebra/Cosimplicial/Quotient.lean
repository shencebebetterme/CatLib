/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:36:12 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Preservation

/-! # Central coboundaries and the cohomology group

Through degree n, the quotient by the action is a group. This is also
the quotient for the printed relation in these degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m n : ℕ} {A : CosimplicialObject GrpCat.{u}}
  (h : GroupCommutativeTo n A) (d : m+1 ≤ n)

theorem le_cutoff (n : ℕ) : n ≤ cutoff n := by
  unfold cutoff
  split <;> omega

/-- Coboundaries in the cocycle subgroup. -/
def boundary : A.obj ⦋m⦌ →* cycles h d :=
  let k := central_faces h (d.trans (le_cutoff n))
  ((Subgroup.center (A.obj ⦋m+1⦌)).subtype.comp (differential k)).codRestrict (cycles h d) fun x => by
    rw [mem_cycles]
    change Cycle A (differential k x).val
    rw [differential_val]
    refine gauge_cycle h (Nat.le_of_succ_le d) (cycle_one A _) ⟨x, ?_⟩
    rw [inv_mul_cancel_right, mul_one]

theorem boundary_apply (x : A.obj ⦋m⦌) :
    (boundary h d x).val = product A (evens m) x * (product A (odds m) x)⁻¹ :=
  differential_val _ x

theorem boundary_central : (boundary h d).range ≤ Subgroup.center (cycles h d) := by
  rintro _ ⟨x,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (differential (central_faces h (d.trans (le_cutoff n))) x).property
    y.val

instance boundary_normal : (boundary h d).range.Normal :=
  Subgroup.normal_of_le_center (boundary_central h d)

theorem gauge_iff_boundary (a b : cycles h d) :
    Gauge A a.val b.val ↔ a⁻¹ * b ∈ (boundary h d).range := by
  rw [MonoidHom.mem_range]
  refine exists_congr fun c => ?_
  rw [← Subtype.val_inj, boundary_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq,
    (product_commute (central_faces h (d.trans (le_cutoff n))) (evens m) c a.val).eq]

/-- The group of cocycles modulo the central subgroup of coboundaries. -/
abbrev CohomologyGroup := cycles h d ⧸ (boundary h d).range

/-- The pointed set of orbits agrees with the group quotient on representatives. -/
def groupEquiv : Cohomology h (Nat.le_of_succ_le d) ≃ CohomologyGroup h d :=
  Quotient.congr (⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩,
    fun _ => rfl, fun _ => rfl⟩ : Cocycles A (m+1) ≃ cycles h d) (fun a b =>
      (gauge_iff_boundary h d ⟨a.val,a.property⟩ ⟨b.val,b.property⟩).trans
        QuotientGroup.leftRel_apply.symm)

@[simp] theorem groupEquiv_apply (a : cycles h d) :
    groupEquiv h d (classOf h (Nat.le_of_succ_le d) ⟨a.val,a.property⟩) =
      (a : CohomologyGroup h d) := rfl

theorem quotient_eq (a b : cycles h d) :
    (a : CohomologyGroup h d) = b ↔ Related A a.val b.val := by
  rw [QuotientGroup.eq, ← gauge_iff_boundary, related_iff_gauge_of_le h (d.trans (le_cutoff _))]

end CatLib.Cosimplicial
