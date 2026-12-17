/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:15:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootLifting
public import CatLib.FusionCategory.Frobenius.CollisionTree
public import CatLib.FusionCategory.Frobenius.OrderedRigidity

/-! # Adding a stationary strand and lifting along the resulting pure action

On the sphere the twists using only strands away from the first one
generate the whole ordered image. The action on the endomorphism space
of a colored block therefore sees all the fixed-vector lifting data on
the full set of cuts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts ColoredBraid
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open DualBlock FullFiber FusionCenter Constituent
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {n : ℕ}

theorem addStrand_pure {g : GroupOn n} (h : g ∈ (endpointPerm n).ker) :
    addStrand n g ∈ (endpointPerm (n+1)).ker := by
  suffices (endpointPerm n).ker ≤ (endpointPerm (n+1)).ker.comap (addStrand n) from this h
  rw [pure_intervals]
  apply (Subgroup.closure_le _).mpr
  rintro _ (he|⟨i,l,_,hi,rfl⟩)
  · exact he.elim
  change endpointPerm (n+1) (addStrand n _) = 1
  rw [External.addStrand_interval i l hi]
  exact (interval_twist _ _ _ (by omega)).pure

def pureStep {I : Type*} (w : Fin (n+1) → I) : (endpointPerm n).ker →* stabilizer w :=
  ((addStrand n).comp (endpointPerm n).ker.subtype).codRestrict _
    fun g => pure_le_stabilizer w (addStrand_pure g.property)

theorem pureStep_range {I : Type 1} (w : Fin (n+1) → I) (r : ℕ) :
    ((projection r _).comp (pureStep w)).range =
      moving r w 1 (Finset.Icc 1 (n+1)) := by
  apply le_antisymm
  · rw [root_eq]
    rintro _ ⟨x,rfl⟩
    exact addStrand_pure x.property
  rw [moving_le]
  intro i hi j hj ij
  have lo := (Finset.mem_Icc.mp hi).1
  have up := (Finset.mem_Icc.mp hj).2
  let g := twist (strand n) (i-1) (j-i)
  let b : (endpointPerm n).ker := ⟨g,(interval_twist n _ _ (by omega)).pure⟩
  refine ⟨b,congrArg (projection r _) (Subtype.ext ?_)⟩
  change addStrand n g = 1 * (between (n+1) i j).val * (1 : GroupOn (n+1))⁻¹
  rw [one_mul,inv_one,mul_one,between_val ij up]
  unfold g
  rw [External.addStrand_interval _ _ (by omega),Nat.sub_add_cancel lo]

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) (w : Fin (n+1) → SimpleClass M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r

theorem pureStep_semisimple (h : FixedLift ((coefficients M r w).ρ.comp
    (moving N w 1 (Finset.Icc 1 (n+1))).subtype)) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let a := (projection N _).comp (pureStep w)
  rw [← pureStep_range] at h
  refine semisimple_of_adjoint (h.transport (dualDisk M w)
    a.rangeRestrict a.rangeRestrict_surjective ?_)
  intro g v
  rw [Representation.linHom_apply, MonoidHom.comp_apply, MonoidHom.comp_apply _ _ g⁻¹, map_inv]
  exact dual_action M r w (pureStep w g) v

end CatLib.Frobenius.Sphere
