/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:21:06 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.SymmetricClass
public import CatLib.FusionCategory.Witt.PointedField

/-! # The pointed image in the super-Witt group

Superization kills precisely the Ising coordinate. It leaves an
order-two semion class and all odd primary factors.
-/

@[expose] public section
noncomputable section
namespace CatLib
namespace Witt.Coordinates

variable {A B X Y : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup X] [AddCommGroup Y] {H : AddSubgroup X}
    (E : A × B ≃+ H) (f : X →+ Y)
    (ker : ∀ x, f x = 0 ↔ ∃ a, (E (a,0)).val = x)

/-- Pass product coordinates through a homomorphism whose entire kernel
is the first component. -/
def imageRight : B ≃+ H.map f := by
  let t := (f.comp H.subtype).comp E.toAddMonoidHom
  let g := t.comp (AddMonoidHom.inr A B)
  have z (a : A) : t (a,0) = 0 := (ker _).mpr ⟨a,rfl⟩
  let j : B →+ H.map f :=
    g.codRestrict _ (fun b => ⟨(E (0,b)).val,(E (0,b)).property,rfl⟩)
  refine AddEquiv.ofBijective j ⟨?_,?_⟩
  · intro u v e
    have q : t (0,u-v) = 0 := by
      have s : t (0,u) = t (0,v) := congrArg Subtype.val e
      rw [show ((0 : A),u-v) = (0,u) - (0,v) by simp, map_sub,s,sub_self]
    obtain ⟨a,h⟩ := (ker _).mp q
    exact sub_eq_zero.mp (congrArg Prod.snd (E.injective (Subtype.ext h))).symm
  intro y
  obtain ⟨x,h,r⟩ := y.property
  obtain ⟨⟨a,b⟩,s⟩ := E.surjective ⟨x,h⟩
  refine ⟨b,Subtype.ext ?_⟩
  have d : t (a,b) = y.val := (congrArg f (congrArg Subtype.val s)).trans r
  rw [show (a,b) = (a,0) + (0,b) by simp,map_add,z,zero_add] at d
  exact d

end Witt.Coordinates

namespace SuperWitt
open Witt
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "J" => Witt.classOf Ising.model

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Superization loses at most a factor of sixteen in the order. -/
theorem baseChange_order_dvd (x : WittGroup k) :
    addOrderOf (baseChange k x) ∣ addOrderOf x ∧
    addOrderOf x ∣ 16 * addOrderOf (baseChange k x) := by
  constructor
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [mul_smul]
  apply pointed_ising_exponent
  apply AddSubgroup.mem_sup_right
  rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker,map_nsmul,addOrderOf_nsmul_eq_zero]

@[simp] theorem baseChange_torsion_iff (x : WittGroup k) :
    IsOfFinAddOrder (baseChange k x) ↔ IsOfFinAddOrder x := by
  obtain ⟨a,b⟩ := baseChange_order_dvd x
  rw [← not_iff_not,← addOrderOf_eq_zero_iff,← addOrderOf_eq_zero_iff]
  constructor
  · intro h
    rw [h,zero_dvd_iff] at a
    exact a
  intro h
  rw [h,zero_dvd_iff,mul_eq_zero] at b
  exact b.resolve_left (by decide)

theorem pointed_ising_image :
    (pointedSubgroup k ⊔ isingSubgroup k).map (baseChange k) =
      (pointedSubgroup k).map (baseChange k) := by
  rw [AddSubgroup.map_sup,sup_eq_left]
  rintro _ ⟨x,h,rfl⟩
  change x ∈ isingSubgroup k at h
  rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker] at h
  rw [h]
  exact AddSubgroup.zero_mem _

/-- Superization in any coordinates splitting off the Ising kernel. -/
def quotientIsing {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {H : AddSubgroup (WittGroup k)} (I : A ≃+ isingSubgroup k)
    (E : A × B ≃+ H) (e : ∀ a, (E (a,0)).val = (I a).val) :
    B ≃+ H.map (baseChange k) := by
  apply Coordinates.imageRight E (baseChange k)
  intro x
  rw [← AddMonoidHom.mem_ker,kernel_eq_isingSubgroup]
  constructor
  · intro h
    obtain ⟨a,s⟩ := I.surjective ⟨x,h⟩
    exact ⟨a,(e a).trans (congrArg Subtype.val s)⟩
  rintro ⟨a,rfl⟩
  rw [e]
  exact (I a).property

/-- Apply superization to a compatible choice of Ising generator and pointed coordinates. -/
def pointedImageFrom (I : ZMod 16 ≃+ isingSubgroup k)
    (E : ((ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+
      ↥(pointedSubgroup k ⊔ isingSubgroup k))
    (e : ∀ a, (E ((a,0),0)).val = (I a).val) :
    (ZMod 2 × OddPointedCoordinates) ≃+ (pointedSubgroup k).map (baseChange k) :=
  (quotientIsing I (AddEquiv.prodAssoc.symm.trans E) e).trans
    (AddEquiv.addSubgroupCongr pointed_ising_image)

/-- Complete coordinates for the pointed image. -/
def pointedImageCoordinates :
    (ZMod 2 × OddPointedCoordinates) ≃+ pointedImage :=
  pointedImageFrom (isingEquiv.trans (AddEquiv.addSubgroupCongr (kernel_eq_isingSubgroup ℂ)))
    pointedIsingCoordinates (fun a => by
      change (pointedIsingCoordinates ((a,0),0)).val = (isingEquiv a).val
      simp [isingEquiv_val])

/-- The same description over any algebraically closed field of characteristic zero. -/
def pointedImageCoordinatesOver (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    (ZMod 2 × OddPointedCoordinates) ≃+ (pointedSubgroup k).map (baseChange k) :=
  pointedImageFrom (isingCoordinatesOver k) (pointedIsingCoordinatesOver k) (fun a => by
    apply (fieldComparison k).injective
    simp [isingEquiv_val])

@[simp] theorem pointedImageCoordinatesOver_val (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (b : ZMod 2) (u : OddPointedCoordinates) :
    (pointedImageCoordinatesOver k (b,u)).val =
      baseChange k (pointedIsingCoordinatesOver k ((0,b),u)).val := rfl

theorem semionDifference_image :
    baseChange ℂ semionDifference = baseChange ℂ (WZW.Generation.primeLine two).val := by
  have z : baseChange ℂ (J) = 0 := by
    rw [← AddMonoidHom.mem_ker,baseChange_ker]
    exact AddSubgroup.mem_zmultiples _
  rw [semionDifference,map_sub,map_nsmul,z,smul_zero,sub_zero]

@[simp] theorem pointedImageCoordinates_val (b : ZMod 2) (u : OddPointedCoordinates) :
    (pointedImageCoordinates (b,u)).val =
      b.val • baseChange ℂ (WZW.Generation.primeLine two).val +
      baseChange ℂ (pointedOddCoordinates u).val := by
  change baseChange ℂ (pointedIsingCoordinates ((0,b),u)).val = _
  simp [semionDifference_image]

end SuperWitt
end CatLib
