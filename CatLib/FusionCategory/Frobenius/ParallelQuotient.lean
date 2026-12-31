/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:18:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveBoundary
public import CatLib.FusionCategory.Frobenius.ComplementTwists
public import CatLib.FusionCategory.Frobenius.CollisionTree
public import CatLib.FusionCategory.Frobenius.CabledPentagon
public import CatLib.FusionCategory.Frobenius.OrderedIntervals

/-! # The full braid quotient for doubling a strand -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open ArtinBraid BraidPadding Sphere Disk Disk.Intervals Disk.Cuts Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Double
variable {n m r i j k : ℕ}

open Association (Pure)

/-- The pure relations are already invariant under the full braid group. -/
def normalRelations (r n : ℕ) : Subgroup (GroupOn n) :=
  (relations r (Pure n)).map (Pure n).subtype

instance (r n : ℕ) : (normalRelations r n).Normal where
  conj_mem := by
    rintro _ ⟨y,h,rfl⟩ a
    refine ⟨reorderPure a y,(QuotientGroup.eq_one_iff _).mp ?_,rfl⟩
    change reorder r a (projection r (Pure n) y) = 1
    rw [show projection r (Pure n) y = 1 from (QuotientGroup.eq_one_iff _).mpr h,map_one]

abbrev Full (r n : ℕ) := GroupOn n ⧸ normalRelations r n

abbrev project (r n : ℕ) : GroupOn n →* Full r n := QuotientGroup.mk' _

def includeOrdered (r n : ℕ) : Ordered r n →* Full r n :=
  QuotientGroup.lift _ ((project r n).comp (Pure n).subtype) fun x h =>
    (QuotientGroup.eq_one_iff _).mpr ⟨x,h,rfl⟩

theorem include_injective (r n : ℕ) : Injective (includeOrdered r n) := by
  intro x y
  obtain ⟨x,rfl⟩ := projection_surjective r _ x
  obtain ⟨y,rfl⟩ := projection_surjective r _ y
  intro h
  obtain ⟨t,m,e⟩ := (QuotientGroup.eq (s := normalRelations r n) (a := x.val) (b := y.val)).mp h
  exact QuotientGroup.eq.mpr ((show t = x⁻¹ * y from Subtype.ext e) ▸ m)

theorem full_period (r : ℕ) {x : GroupOn n} (h : DiskTwist x) :
    project r n x ^ r = 1 :=
  (map_pow (includeOrdered r n) (projection r _ ⟨x,h.pure⟩) r).symm.trans
    (by rw [projection_period r _ _ h,map_one])

theorem full_outer (r : ℕ) {x : GroupOn n} (h : OuterTwist x) :
    project r n x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨⟨x,h.disk.pure⟩,kill_outer r _ _ h,rfl⟩

theorem full_complement (r : ℕ) (e : k+m = n) :
    project r n (twist (strand n) 0 k) = project r n (twist (strand n) k m) := by
  have le : outer n ≤ (project r n).ker := by
    apply Subgroup.normalClosure_le_normal
    intro x h
    exact MonoidHom.mem_ker.mpr (full_outer r h)
  exact congrArg (QuotientGroup.lift (outer n) (project r n) le) (sphere_complement k m e)

end Double

end CatLib.Frobenius.Growth
