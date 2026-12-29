/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:43:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySCoordinates
public import CatLib.FusionCategory.Witt.PropertySWeak

/-! # Property S factors together with pointed and Ising categories

The pointed and Ising subgroup is disjoint even from the order-two
summands of the property S subgroup. The direct product coordinates
detect all mixed relations. All finite-order classes in this generated
subgroup are killed by sixteen.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open PropertySProduct
open scoped Classical DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {x y : WittGroup k} {L M : List (Model k)}

theorem propertyS_disjoint_pointed_ising :
    Disjoint (propertySSubgroup k) (pointedSubgroup k ⊔ isingSubgroup k) := by
  rw [AddSubgroup.disjoint_def]
  intro x h
  obtain ⟨L,l,rfl⟩ := mem_propertyS_iff.mp h
  exact (mem_iff_zero l).mp

theorem PropertySProduct.mixed_iff (l : Letters L) (m : Letters M)
    (a : x ∈ pointedSubgroup k ⊔ isingSubgroup k)
    (b : y ∈ pointedSubgroup k ⊔ isingSubgroup k) :
    classOf (Model.tensorList L) + x = classOf (Model.tensorList M) + y ↔
      x = y ∧ ∀ z, signedMultiplicity L z = signedMultiplicity M z ∧
        (z = -z → parityMultiplicity L z = parityMultiplicity M z) := by
  rw [← equal_iff l m]
  constructor
  · intro h
    have e : classOf (Model.tensorList L) - classOf (Model.tensorList M) = y - x := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm y,h]
    have hL := mem_propertyS_iff.mpr ⟨L,l,rfl⟩
    have hM := mem_propertyS_iff.mpr ⟨M,m,rfl⟩
    have z := AddSubgroup.disjoint_def.mp propertyS_disjoint_pointed_ising
      ((propertySSubgroup k).sub_mem hL hM) (e.symm ▸ AddSubgroup.sub_mem _ b a)
    exact ⟨(sub_eq_zero.mp (e.symm.trans z)).symm,sub_eq_zero.mp z⟩
  exact fun h => congrArg₂ (· + ·) h.2 h.1

/-- The finite-order part of the property S subgroup is elementary
abelian of exponent dividing two. -/
theorem propertyS_torsion_iff (h : x ∈ propertySSubgroup k) :
    IsOfFinAddOrder x ↔ 2 • x = 0 := by
  refine ⟨fun t => ?_,fun z => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,z⟩⟩
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  obtain ⟨a,p⟩ := (propertySCoordinates k).surjective ⟨x,h⟩
  have b : n • a = 0 := by
    apply (propertySCoordinates k).injective
    rw [map_nsmul,p,map_zero]
    exact Subtype.ext e
  have c : 2 • a = 0 := by
    apply DFinsupp.ext
    intro i
    have d := congrArg (fun f => f i) b
    rw [DFinsupp.smul_apply,DFinsupp.zero_apply] at d ⊢
    suffices ∀ m : ℕ, (m = 0 ∨ m = 2) → ∀ z : ZMod m, n • z = 0 → 2 • z = 0 by
      exact this (modulus i) (by unfold modulus;split <;> simp) _ d
    rintro m (rfl|rfl) z u
    · have z0 : (z : ℤ) = 0 := nsmul_right_injective hn.ne' (u.trans (smul_zero n).symm)
      rw [z0,smul_zero]
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have q := congrArg (propertySCoordinates k) c
  rw [map_nsmul,map_zero,p] at q
  exact congrArg Subtype.val q

theorem propertyS_mixed_torsion_iff
    (h : x ∈ propertySSubgroup k ⊔ (pointedSubgroup k ⊔ isingSubgroup k)) :
    IsOfFinAddOrder x ↔ 16 • x = 0 := by
  refine ⟨fun t => ?_,fun z => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨16,by decide,z⟩⟩
  obtain ⟨u,a,v,b,rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨n,pos,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  rw [smul_add] at e
  have z : n • u = 0 := AddSubgroup.disjoint_def.mp propertyS_disjoint_pointed_ising
    (AddSubgroup.nsmul_mem _ a n) (by
      rw [eq_neg_iff_add_eq_zero.mpr e]
      exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem _ b n))
  have q := (propertyS_torsion_iff a).mp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,pos,z⟩)
  rw [smul_add,pointed_ising_exponent b,add_zero,show (16 : ℕ) = 8*2 by rfl,mul_smul,q,smul_zero]

variable (k)

/-- Simultaneous coordinates, including the odd primary summands. -/
def propertySMixedCoordinates :
    ((⨁ i : Index k, ZMod (modulus i)) × (ZMod 16 × ZMod 2) × OddPointedCoordinates) ≃+
      ↥(propertySSubgroup k ⊔ (pointedSubgroup k ⊔ isingSubgroup k)) :=
  ((propertySCoordinates k).prodCongr (pointedIsingCoordinatesOver k)).trans
    (Coordinates.combine propertyS_disjoint_pointed_ising)

@[simp] theorem propertySMixedCoordinates_val (a b) :
    (propertySMixedCoordinates k (a,b)).val =
      (propertySCoordinates k a).val + (pointedIsingCoordinatesOver k b).val := rfl

end CatLib.Witt
