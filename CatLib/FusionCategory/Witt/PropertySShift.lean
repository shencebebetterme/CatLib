/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:54 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySMixed
public import CatLib.FusionCategory.SuperWitt.PropertySImage

/-! # Independent generators with pointed or Ising summands

Adding a fixed weakly group-theoretical class to each free property S
generator leaves the family independent. The shifted subgroup is still
disjoint from the weakly group-theoretical subgroup. In particular it
injects into the super-Witt group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open scoped DirectSum Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {ι : Type*}

/-- Torsion-freeness of the integer coordinates, including infinitely
many generators. -/
theorem Coordinates.integerSum_uniqueDiv : HasUniqueDiv (⨁ _ : ι, ℤ) := by
  constructor
  intro n hn a b h
  apply DFinsupp.ext
  intro i
  apply nsmul_right_injective hn
  exact congrArg (fun f => f i) h

namespace PropertySProduct
variable [DecidableEq ι] {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (F : ι → Model k) (u : ι → WittGroup k)

local notation "P" => (pointedSubgroup k ⊔ isingSubgroup k)

def shift : (⨁ _ : ι, ℤ) →+ WittGroup k :=
  DirectSum.toAddMonoid (fun i => zmultiplesHom _ (classOf (F i) + u i))

@[simp] theorem shift_of (i : ι) (m : ℤ) :
    shift F u (DirectSum.of _ i m) = m • (classOf (F i) + u i) :=
  DirectSum.toAddMonoid_of _ _ _

theorem shift_le {H : AddSubgroup (WittGroup k)} :
    (shift F u).range ≤ H ↔ ∀ i, classOf (F i) + u i ∈ H := by
  refine ⟨fun h i => h ⟨DirectSum.of _ i 1,by rw [shift_of,one_smul]⟩,?_⟩
  rintro h _ ⟨x,rfl⟩
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero];exact H.zero_mem
  | of i m => rw [shift_of];exact H.zsmul_mem (h i) m
  | add _ _ a b => rw [map_add];exact H.add_mem a b

variable (s : ∀ i, (F i).PropertyS)
    (sep : ∀ i j, classOf (F i) = classOf (F j) ∨ classOf (F i) = -classOf (F j) → i = j)
    (ord : ∀ i, addOrderOf (classOf (F i)) = 0) (w : ∀ i, u i ∈ pointedSubgroup k ⊔ isingSubgroup k)
include s sep ord w

theorem shift_weak_iff (x : ⨁ _ : ι, ℤ) : shift F u x ∈ P ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; rw [map_zero];exact AddSubgroup.zero_mem _⟩
  let c : (⨁ _ : ι, ℤ) ≃+ ↥(⨆ i, AddSubgroup.zmultiples (classOf (F i))) :=
    coordinates F s sep (m:=fun _ => 0) ord
  have d : shift F u x - (c x).val ∈ P := by
    clear h
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i m =>
      rw [shift_of,show (c (DirectSum.of _ i m)).val = m • classOf (F i) from
        coordinates_of F s sep ord i m,smul_add,add_sub_cancel_left]
      exact (P).zsmul_mem (w i) m
    | add x y a b =>
      rw [map_add,map_add,AddSubgroup.coe_add,add_sub_add_comm]
      exact (P).add_mem a b
  have a : (c x).val ∈ propertySSubgroup k :=
    (show (⨆ i, AddSubgroup.zmultiples (classOf (F i))) ≤ propertySSubgroup k from
      iSup_le fun i => AddSubgroup.zmultiples_le.mpr (s i).mem) (c x).property
  have z := AddSubgroup.disjoint_def.mp propertyS_disjoint_pointed_ising a
    (show (c x).val ∈ P from by simpa using (P).sub_mem h d)
  exact c.injective ((show c x = 0 from Subtype.ext z).trans (map_zero c).symm)

theorem shift_injective : Function.Injective (shift F u) := by
  intro x y e
  apply sub_eq_zero.mp
  apply (shift_weak_iff F u s sep ord w _).mp
  rw [map_sub,e,sub_self]
  exact AddSubgroup.zero_mem _

theorem shift_disjoint : Disjoint (shift F u).range P := by
  rw [AddSubgroup.disjoint_def]
  rintro _ ⟨x,rfl⟩ h
  rw [(shift_weak_iff F u s sep ord w x).mp h,map_zero]

def shiftCoordinates : (⨁ _ : ι, ℤ) ≃+ (shift F u).range :=
  AddMonoidHom.ofInjective (shift_injective F u s sep ord w)

theorem shift_super_injective :
    Set.InjOn (SuperWitt.baseChange k) ((shift F u).range : Set (WittGroup k)) :=
  SuperWitt.injective_of_disjoint (shift_disjoint F u s sep ord w)

def shiftSuperCoordinates :
    (⨁ _ : ι, ℤ) ≃+ (shift F u).range.map (SuperWitt.baseChange k) :=
  (shiftCoordinates F u s sep ord w).trans
    (Coordinates.imageOfInjOn _ _ (shift_super_injective F u s sep ord w))

end PropertySProduct
end CatLib.Witt
