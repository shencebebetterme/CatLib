/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:45:15 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PointedCoordinates
public import CatLib.FusionCategory.Witt.PropertySMixed

/-! # Property S summands survive superization

All ordinary property S summands inject into the super-Witt group and
their image is disjoint from the image of the pointed subgroup. This
also gives coordinates for their joint image.
-/

@[expose] public section
noncomputable section
namespace CatLib

namespace Witt.Coordinates
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (H : AddSubgroup A) (h : Set.InjOn f (H : Set A))

/-- An injective restriction identifies a subgroup with its image. -/
def imageOfInjOn : H ≃+ H.map f := by
  let g := (f.comp H.subtype).codRestrict (H.map f) (fun x => ⟨x.val,x.property,rfl⟩)
  refine AddEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y e
    exact Subtype.ext (h x.property y.property (congrArg Subtype.val e))
  intro z
  obtain ⟨x,m,e⟩ := z.property
  exact ⟨⟨x,m⟩,Subtype.ext e⟩

end Witt.Coordinates

namespace SuperWitt
open Witt Witt.PropertySProduct
open scoped DirectSum Classical
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

def propertySImage (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    AddSubgroup (SuperWittGroup k) :=
  (propertySSubgroup k).map (baseChange k)

section Disjoint
variable {H : AddSubgroup (WittGroup k)} (d : Disjoint H (pointedSubgroup k ⊔ isingSubgroup k))
include d

theorem mem_pointedImage_iff_of_disjoint {x : WittGroup k} (h : x ∈ H) :
    baseChange k x ∈ (pointedSubgroup k).map (baseChange k) ↔ x = 0 := by
  constructor
  · rintro ⟨y,p,e⟩
    have a : x - y ∈ isingSubgroup k := by
      rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker,map_sub,e,sub_self]
    exact AddSubgroup.disjoint_def.mp d h
      (AddSubgroup.mem_sup.mpr ⟨y,p,x-y,a,add_sub_cancel _ _⟩)
  rintro rfl
  rw [map_zero]
  exact AddSubgroup.zero_mem _

theorem injective_of_disjoint :
    Set.InjOn (baseChange k) (H : Set (WittGroup k)) := by
  intro x hx y hy e
  apply sub_eq_zero.mp
  apply (mem_pointedImage_iff_of_disjoint d (H.sub_mem hx hy)).mp
  rw [map_sub,e,sub_self]
  exact AddSubgroup.zero_mem _

theorem disjoint_pointedImage :
    Disjoint (H.map (baseChange k)) ((pointedSubgroup k).map (baseChange k)) := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨x,h,rfl⟩ p
  rw [(mem_pointedImage_iff_of_disjoint d h).mp p,map_zero]

end Disjoint

theorem propertyS_mem_pointedImage_iff {x : WittGroup k} (h : x ∈ propertySSubgroup k) :
    baseChange k x ∈ (pointedSubgroup k).map (baseChange k) ↔ x = 0 :=
  mem_pointedImage_iff_of_disjoint propertyS_disjoint_pointed_ising h

theorem injective_on_propertyS :
    Set.InjOn (baseChange k) (propertySSubgroup k : Set (WittGroup k)) :=
  injective_of_disjoint propertyS_disjoint_pointed_ising

theorem propertySImage_disjoint :
    Disjoint (propertySImage k) ((pointedSubgroup k).map (baseChange k)) :=
  disjoint_pointedImage propertyS_disjoint_pointed_ising

/-- The signed and binary multiplicities are complete even after
superization, including for words containing self-reverse factors. -/
theorem propertyS_words_eq_iff {L M : List (Witt.Model k)} (l : Letters L) (m : Letters M) :
    baseChange k (Witt.classOf (Witt.Model.tensorList L)) =
      baseChange k (Witt.classOf (Witt.Model.tensorList M)) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity M x ∧
        (x = -x → parityMultiplicity L x = parityMultiplicity M x) := by
  rw [← equal_iff l m]
  exact ⟨injective_on_propertyS (mem_propertyS_iff.mpr ⟨L,l,rfl⟩)
    (mem_propertyS_iff.mpr ⟨M,m,rfl⟩),congrArg _⟩

variable (k)

def propertySImageCoordinates :
    (⨁ i : Index k, ZMod (modulus i)) ≃+ propertySImage k :=
  (propertySCoordinates k).trans
    (Coordinates.imageOfInjOn (baseChange k) _ injective_on_propertyS)

@[simp] theorem propertySImageCoordinates_val (a) :
    (propertySImageCoordinates k a).val =
      baseChange k (propertySCoordinates k a).val := rfl

/-- The Ising coordinates disappear. Every other coordinate remains. -/
def pointedPropertySImageCoordinates :
    ((⨁ i : Index k, ZMod (modulus i)) × ZMod 2 × OddPointedCoordinates) ≃+
      ↥(propertySImage k ⊔ (pointedSubgroup k).map (baseChange k)) :=
  ((propertySImageCoordinates k).prodCongr (pointedImageCoordinatesOver k)).trans
    (Coordinates.combine propertySImage_disjoint)

end SuperWitt
end CatLib
