/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:42:07 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Actions
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Subgroup modules in the ordered powerset monoid

The ordered monoid of subsets of a group uses pointwise product.
A subgroup is an algebra, and right modules over it are unions of
left cosets. For a normal subgroup this presentation identifies the
module order with the powerset of the quotient group. The calculation
will also determine the tensor and duals of the local modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] (H : Subgroup G)

/-- A subgroup is a unital idempotent for pointwise set product. -/
def subgroup : Alg (Set G) where
  obj := H
  alg := algebra (Set.one_subset.mpr H.one_mem)
    (Set.mul_subset_iff.mpr fun _ hx _ hy => H.mul_mem hx hy)

/-- The right module law is saturation under multiplication by
every element of the subgroup. -/
theorem subgroup_fixed (X : Set G) :
    X * (H : Set G) = X ↔ ∀ x ∈ X, ∀ h ∈ H, x * h ∈ X :=
  ((subgroup H).right_fixed_iff X).trans Set.mul_subset_iff

/-- A subgroup inclusion is a morphism of ordered algebras. -/
def inclusion {H L : Subgroup G} (i : H ≤ L) : (subgroup H).alg.Hom (subgroup L).alg :=
  Ordered.hom _ _ i

variable [H.Normal]

/-- Saturation is precisely the preimage of the image in the quotient group. -/
theorem saturation (X : Set G) :
    (QuotientGroup.mk' H) ⁻¹' ((QuotientGroup.mk' H) '' X) = X * (H : Set G) := by
  ext g
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, he⟩ := (QuotientGroup.mk'_eq_mk' H).mp h
    exact Set.mem_mul.mpr ⟨x,hx,y,hy,he⟩
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := Set.mem_mul.mp h
    exact ⟨x,hx,(QuotientGroup.mk'_eq_mk' H).mpr ⟨y,hy,he⟩⟩

/-- Pull a set of cosets back to a saturated subset. -/
def liftCosets (Y : Set (G ⧸ H)) : (subgroup H).Right :=
  ⟨(QuotientGroup.mk' H) ⁻¹' Y, by
    change _ * (H : Set G) = _
    rw [← saturation, Set.image_preimage_eq _ (QuotientGroup.mk'_surjective H)]⟩

/-- The order of right modules is the full powerset of the quotient,
with inclusions as arrows. -/
def cosets : (subgroup H).Right ≃o Set (G ⧸ H) where
  toFun X := (QuotientGroup.mk' H) '' X.val
  invFun := liftCosets H
  left_inv X := Subtype.ext ((saturation H X.val).trans X.property)
  right_inv Y := Set.image_preimage_eq Y (QuotientGroup.mk'_surjective H)
  map_rel_iff' := by
    intro X Y
    change ((QuotientGroup.mk' H) '' X.val ⊆ (QuotientGroup.mk' H) '' Y.val) ↔ X.val ⊆ Y.val
    refine ⟨fun h => ?_, Set.image_mono⟩
    have e := Set.preimage_mono (f := QuotientGroup.mk' H) h
    rw [saturation, saturation] at e
    exact X.property.symm.le.trans (e.trans Y.property.le)

/-- The algebra itself maps to the singleton identity coset. -/
theorem cosets_unit : (QuotientGroup.mk' H) '' (H : Set G) = 1 := by
  ext q
  change (∃ g ∈ H, QuotientGroup.mk' H g = q) ↔ q = 1
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (QuotientGroup.eq_one_iff g).2 hg
  · rintro rfl
    exact ⟨1,H.one_mem,map_one _⟩

/-- The comparison lifts to the 2-category of coherent right modules. -/
def cosetBiequivalence :
    Biequivalence (LocallyDiscrete (subgroup H).RightObject) (LocallyDiscrete (Set (G ⧸ H))) :=
  liftEquivalence ((subgroup H).rightOrderIso.trans (cosets H))

end CatLib.TwoCategory.Gray.Ordered.Alg
