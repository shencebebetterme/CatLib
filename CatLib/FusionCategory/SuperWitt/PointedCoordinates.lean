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

theorem pointed_ising_image :
    (pointedSubgroup ℂ ⊔ isingSubgroup ℂ).map (baseChange ℂ) = pointedImage := by
  rw [AddSubgroup.map_sup,pointedImage,sup_eq_left]
  rintro _ ⟨x,h,rfl⟩
  change x ∈ isingSubgroup ℂ at h
  rw [← kernel_eq_isingSubgroup,AddMonoidHom.mem_ker] at h
  rw [h]
  exact AddSubgroup.zero_mem _

/-- Group the independent factors in the tail, leaving Ising in front. -/
def splitIsing : (ZMod 16 × ZMod 2 × OddPointedCoordinates) ≃+
    ↥(pointedSubgroup ℂ ⊔ isingSubgroup ℂ) :=
  AddEquiv.prodAssoc.symm.trans pointedIsingCoordinates

theorem splitIsing_ker (x : WittGroup ℂ) :
    baseChange ℂ x = 0 ↔ ∃ a, (splitIsing (a,0)).val = x := by
  have e (a : ZMod 16) : (splitIsing (a,0)).val = a.val • (J) := by
    change (pointedIsingCoordinates ((a,0),0)).val = _
    simp
  rw [← AddMonoidHom.mem_ker,baseChange_ker]
  constructor
  · intro h
    obtain ⟨a,s⟩ := (Coordinates.cycle Fermionic.ising_order).surjective ⟨x,h⟩
    exact ⟨a,(e a).trans ((Coordinates.cycle_val Fermionic.ising_order a).symm.trans
      (congrArg Subtype.val s))⟩
  rintro ⟨a,rfl⟩
  rw [e]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

/-- Complete coordinates for the pointed image. -/
def pointedImageCoordinates :
    (ZMod 2 × OddPointedCoordinates) ≃+ pointedImage :=
  (Coordinates.imageRight splitIsing (baseChange ℂ) splitIsing_ker).trans
    (AddEquiv.addSubgroupCongr pointed_ising_image)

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
