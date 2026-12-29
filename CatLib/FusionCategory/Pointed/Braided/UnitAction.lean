/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:35 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Isometry
public import CatLib.TensorCategory.Equivariantization.Orbit
public import CatLib.TensorCategory.Extension.InvertibleCoefficients
public import CatLib.TensorCategory.Extension.Lift
import CatLib.TensorCategory.SimpleGroup.Laws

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

variable [PointedFusionCategory k C] [BraidedCategory C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C]

theorem unitAction_free
    (free : ∀ (X : C) [Simple X], ¬ Nonempty (X ≅ 𝟙_ C) → simpleStabilizer G X = ⊥)
    (g : G) (a : (Skeleton C)ˣ) (ha : a ≠ 1) (fix : unitAction k G C g a = a) : g = 1 := by
  let hx := units_groupOfSimples k C
  let := hx.simple a
  have ne : ¬ Nonempty (rep a ≅ 𝟙_ C) := fun ⟨i⟩ =>
    ha (hx.eq_of_iso (i ≪≫ (hx.unit_iso hx.simple_unit).some.symm))
  have e := unitActionIso k G C g a
  rw [fix] at e
  have m := (mem_simpleStabilizer_iff G (rep a) g).mpr ⟨e⟩
  rw [free _ ne] at m
  exact m

theorem unitAction_isometry [IsAlgClosed k] (g : G) (a : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).q (unitAction k G C g a) = (fusionForm k C).q a := by
  let := finiteUnits k C
  let : (act C g).Additive := Functor.additive_of_preserves_binary_products _
  let : (act C g).Braided := IsBraidedGroupAction.braidedFunctor g
  exact diagonal_of_functor (q := (fusionForm k C).q) (r := (fusionForm k C).q)
    (units_groupOfSimples k C) (self_fusionForm k C) (self_fusionForm k C)
    (unitAction k G C g).toMonoidHom (act C g) (fun x => ⟨unitActionIso k G C g x⟩) a

end CatLib.CategoricalGroupAction
