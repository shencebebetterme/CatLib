/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:06:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChamberSection

/-! # Changing the marking of an ordered disk before passing to colors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid BraidPadding Sphere ColoredBraid Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)

def reorderPure : (endpointPerm n).ker →* (endpointPerm n).ker :=
  ((MulAut.conj a).toMonoidHom.comp (endpointPerm n).ker.subtype).codRestrict _
    fun x => (inferInstance : (endpointPerm n).ker.Normal).conj_mem _ x.property a

theorem reorderPure_surjective : Function.Surjective (reorderPure a) := by
  intro x
  refine ⟨reorderPure a⁻¹ x,Subtype.ext ?_⟩
  change a * (a⁻¹ * x.val * (a⁻¹)⁻¹) * a⁻¹ = x.val
  group

/-- Transport by a braid, even if its permutation changes the colors. -/
def reorder : Ordered r n →* Ordered r n := by
  let P := (endpointPerm n).ker
  let f := (projection r P).comp (reorderPure a)
  refine QuotientGroup.lift _ f (lift_condition r P _ ?_ ?_)
  · intro b hb
    rw [map_pow]
    exact projection_period r P _ (hb.conjugate a)
  · intro b hb
    exact (QuotientGroup.eq_one_iff _).mpr (kill_outer r P _ (hb.conjugate a))

theorem reorder_surjective : Function.Surjective (reorder r a) := by
  intro x
  obtain ⟨g,rfl⟩ := projection_surjective r _ x
  obtain ⟨k,rfl⟩ := reorderPure_surjective a g
  exact ⟨projection r _ k,rfl⟩

def chartMap : Ordered r n →* Colored r w := (orderedMap r w).comp (reorder r a)

theorem chartMap_loop (i j : ℕ) :
    chartMap r w a (projection r _ (between n i j)) = loop r w a i j := rfl

theorem chartMap_semisimple {A : Rep.{0} ℂ (Colored r w)} [FiniteDimensional ℂ A]
    (ss : (pull A (orderedMap r w)).ρ.IsSemisimpleRepresentation) :
    (pull A (chartMap r w a)).ρ.IsSemisimpleRepresentation := by
  let : FiniteDimensional ℂ (pull A (orderedMap r w)) := inferInstanceAs (FiniteDimensional ℂ A)
  apply factor_semisimple ss (reorder r a)
  intro g
  obtain ⟨k,rfl⟩ := reorder_surjective r a g
  exact ⟨k,1,(mul_one _).symm,fun _ => Commute.one_left _⟩

end CatLib.Frobenius.Disk.Cuts
