/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.MultifusionPrimitives
public import CatLib.FusionCategory.Deformation.MultifusionSecondDifferential
public import CatLib.FusionCategory.Deformation.MultifusionThirdDifferential
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator
public import CatLib.FusionCategory.Deformation.FormalGaugeUnit

/-! # Formal rigidity of the associator of a multifusion category -/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory InternalHochschild InternalHochschild.Words
attribute [local instance] tupleCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]

/-- The two- and three-variable deformation complex is exact at associator cochains. -/
theorem multifusion_range_d₂_eq_ker_d₃ :
    LinearMap.range (d₂ (𝟭 C) k) = LinearMap.ker (d₃ C k) := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact d₃_d₂ C k b
  · intro hc
    obtain ⟨b,hb⟩ := multifusion_exists_primitive_coordinates k C 2 (packThree k c) (by
      change tensorBoundary 3 (tensorCoordinates k C 3 (packThree k c)).val = 0
      rw [coordinates_packThree,tensorBoundary_threeWord k c hc])
    change tensorBoundary 2 (tensorCoordinates k C 2 b).val = (tensorCoordinates k C 3 (packThree k c)).val at hb
    rw [coordinates_unpackTwo,tensorBoundary_twoWord,coordinates_packThree] at hb
    have h := (tensorCoordinates k C 3).injective (Subtype.ext (by
      rw [coordinates_packThree,coordinates_packThree]
      exact hb :
        (tensorCoordinates k C 3 (packThree k (d₂ (𝟭 C) k (unpackTwo k b)))).val =
          (tensorCoordinates k C 3 (packThree k c)).val))
    refine ⟨unpackTwo k b,?_⟩
    ext X Y Z
    have e := NatTrans.congr_app h (X,Y,Z,PUnit.unit)
    apply (cancel_mono (trimThree k X Y Z).inv).mp
    apply (cancel_epi (α_ X Y Z).inv).mp
    apply (cancel_epi (trimThree k X Y Z).hom).mp
    exact e

/-- The deformation-theoretic third cohomology group vanishes for multifusion categories. -/
theorem multifusion_subsingleton_H3 : Subsingleton (H3 C k) := by
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (threeBoundaries C k) x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (threeBoundaries C k) y
  apply (classOf₃_eq_iff C k v w).mpr
  rw [← LinearMap.mem_range,multifusion_range_d₂_eq_ker_d₃]
  exact (v - w).property

/-- Any two infinitesimal associators are related by an infinitesimal gauge. -/
theorem AssociatorDeformation.multifusion_rigidity (x y : AssociatorDeformation C) : x.Gauge y := by
  let := multifusion_subsingleton_H3 k C
  exact AssociatorDeformation.rigidity_of_subsingleton_H3 k x y

/-- Simultaneous rigidity of the associator and both unitors (EGNO
9.1.4). The formal tensorator and unit comparison reduce to identities. -/
theorem FormalMonoidal.multifusion_rigidity (x : FormalMonoidal C) :
    Nonempty (x.Gauge (FormalMonoidal.trivial C)) := by
  let := multifusion_subsingleton_H3 k C
  exact FormalMonoidal.rigidity_of_subsingleton_H3 k x

/-- The pentagon alone suffices. Complete the associator by cancellation
and forget the unit component of the resulting formal gauge. -/
theorem FormalAssociator.multifusion_rigidity (x : FormalAssociator C) :
    Nonempty (FormalAssociator.Gauge x (FormalAssociator.trivial C)) :=
  FormalMonoidal.gauge_iff.mp (FormalMonoidal.multifusion_rigidity k C x.withUnit)

end CatLib.DavydovYetter
