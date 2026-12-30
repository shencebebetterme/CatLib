/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:35 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitForm
public import CatLib.TensorCategory.Equivariantization.Orbit
public import CatLib.TensorCategory.Extension.InvertibleCoefficients
public import CatLib.TensorCategory.Extension.Lift

/-! # The isometric action on tensor-invertible classes

Pass from a categorical action to its group of autoequivalence classes
and use the action on the invertible objects. For pointed categories this
also describes the action on all simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory PointedBraiding BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k G C : Type*) [Field k] [Group G] [Category* C]

section
variable [MonoidalCategory C] [BraidedCategory C] [Abelian C] [Linear k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C]

/-- Forget coherence to get the action on equivalence classes. -/
def braidedClasses : G →* BraidedAutEquivClass k C :=
  letI (g : G) : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  MonoidHom.mk' (fun g => of (braidedEquivalence k C g)) (by
    intro g h
    rw [of_mul,of_eq_iff]
    exact ⟨(mulIso C g h).symm,inferInstanceAs (mulIso C g h).inv.IsMonoidal⟩)

/-- The induced action on invertible isomorphism classes. -/
abbrev unitAction : G →* MulAut (Skeleton C)ˣ := invertibleCoefficients (braidedClasses k G C)

def unitActionIso (g : G) (a : (Skeleton C)ˣ) :
    (act C g).obj (rep a) ≅ rep (unitAction k G C g a) :=
  (fromSkeletonToSkeletonIso ((act C g).obj (rep a))).symm

end

variable [FiniteTensorCategory k C] [BraidedCategory C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C]

theorem unitAction_free
    (free : ∀ (X : C) [Simple X], ¬ Nonempty (X ≅ 𝟙_ C) → simpleStabilizer G X = ⊥)
    (g : G) (a : (Skeleton C)ˣ) (ha : a ≠ 1) (fix : unitAction k G C g a = a) : g = 1 := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let := (invertible a).simple
  have ne : ¬ Nonempty (rep a ≅ 𝟙_ C) := by
    intro e
    apply ha
    exact Units.ext ((toSkeleton_fromSkeleton_obj a.val).symm.trans
      (toSkeleton_eq_toSkeleton_iff.mpr e))
  have e := unitActionIso k G C g a
  rw [fix] at e
  have m := (mem_simpleStabilizer_iff G (rep a) g).mpr ⟨e⟩
  rw [free _ ne] at m
  exact m

theorem unitAction_isometry (g : G) (a : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).q (unitAction k G C g a) = (fusionForm k C).q a := by
  let := finiteUnits k C
  let : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  let : (act C g).Braided := IsBraidedGroupAction.braidedFunctor g
  exact raw_map (k := k) (act C g) a

end CatLib.CategoricalGroupAction
