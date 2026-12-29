/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:35:13 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Transporting ribbon structures along a braided equivalence

Pullback along the inverse transports the entire set of ribbon structures.
The forward functor then preserves the twist on every object.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [RigidCategory C] [RigidCategory D] (E : C ≌ D)

theorem map_pullback_inverse [E.inverse.Braided] (r : RibbonStructure C) (X : C) :
    E.functor.map (r.θ.hom.app X) = (r.pullback E.inverse).θ.hom.app (E.functor.obj X) := by
  apply E.inverse.map_injective
  rw [map_pullback]
  apply (cancel_epi (E.unitIso.hom.app X)).mp
  exact (E.unitIso.hom.naturality (r.θ.hom.app X)).symm.trans
    (r.θ.hom.naturality (E.unitIso.hom.app X)).symm

/-- A fully faithful braided functor determines the source ribbon structure
uniquely once the twist on its image is given. -/
theorem pullback_eq_iff (F : C ⥤ D) [F.Full] [F.Faithful] [F.Braided]
    (r : RibbonStructure C) (s : RibbonStructure D) :
    s.pullback F = r ↔ ∀ X, F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) := by
  constructor
  · rintro rfl X
    exact s.map_pullback F X
  · intro h
    apply ext_twist
    apply Iso.ext
    ext X
    exact F.map_injective ((s.map_pullback F X).trans (h X).symm)

variable [E.functor.Braided]

theorem pullback_inverse [E.inverse.Braided] (r : RibbonStructure C) :
    (r.pullback E.inverse).pullback E.functor = r :=
  (pullback_eq_iff _ _ _).mpr (map_pullback_inverse E r)

/-- The transport bijection for all ribbon structures. -/
def equivOfBraided : RibbonStructure C ≃ RibbonStructure D := by
  letI := inverseBraided E
  letI : E.symm.functor.Braided := inferInstanceAs E.inverse.Braided
  letI : E.symm.inverse.Braided := inferInstanceAs E.functor.Braided
  exact ⟨fun r => r.pullback E.inverse, fun s => s.pullback E.functor,
    pullback_inverse E, pullback_inverse E.symm⟩

theorem equivOfBraided_eq_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    equivOfBraided E r = s ↔ ∀ X, E.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.functor.obj X) := by
  rw [← (equivOfBraided E).eq_symm_apply, eq_comm]
  exact pullback_eq_iff E.functor r s

theorem map_equivOfBraided (r : RibbonStructure C) (X : C) :
    E.functor.map (r.θ.hom.app X) = (equivOfBraided E r).θ.hom.app (E.functor.obj X) :=
  (equivOfBraided_eq_iff E _ _).mp rfl X

end CatLib.RibbonStructure
