/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:19:42 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalCocycle
public import Mathlib.Algebra.Group.MinimalAxioms

/-! # Changing the group multiplication by the transgressed cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A

abbrev q : G →* (K) := QuotientGroup.mk' D.A

@[simp] theorem q_subgroup (a : D.A) : D.q a.val = 1 := (QuotientGroup.eq_one_iff _).mpr a.property

theorem action_mul (x : G) (a : D.A) :
    (D.action (D.q x) a).val * x = x * a.val :=
  inv_mul_cancel_right _ _

namespace System
variable {D} (S : D.System)

/-- The original set, with the multiplication of Etingof–Gelaki (3). -/
def Twist (_ : D.System) := G

local notation "T" => Twist S

def label : (T) ≃ G := Equiv.refl _
instance [Finite G] : Finite (T) := Finite.of_injective S.label S.label.injective
theorem card : Nat.card (T) = Nat.card G := Nat.card_congr S.label

variable [Finite G]
instance : One (T) := ⟨S.label.symm 1⟩
instance : Mul (T) :=
  ⟨fun x y => S.label.symm ((S.correction (D.q (S.label x)) (D.q (S.label y))).val *
    (S.label x * S.label y))⟩
instance : Inv (T) :=
  ⟨fun x => S.label.symm ((S.correction (D.q (S.label x))⁻¹ (D.q (S.label x))).val⁻¹ *
    (S.label x)⁻¹)⟩

omit [Finite G] in
@[simp] theorem label_one : S.label 1 = 1 := rfl
theorem label_mul (x y : T) :
    S.label (x*y) = (S.correction (D.q (S.label x)) (D.q (S.label y))).val *
      (S.label x * S.label y) := rfl

@[simp] theorem q_mul (x y : T) :
    D.q (S.label (x*y)) = D.q (S.label x) * D.q (S.label y) := by
  rw [label_mul, map_mul, q_subgroup, one_mul,map_mul]

instance : Group (T) := by
  apply Group.ofLeftAxioms
  · intro x y z
    apply S.label.injective
    let a := D.q (S.label x)
    let c := D.q (S.label y)
    let d := D.q (S.label z)
    rw [label_mul, q_mul, label_mul, label_mul S x (y*z), q_mul, label_mul S y z,
      ← mul_assoc (S.label x) (S.correction c d).val, ← action_mul,
      mul_assoc (S.correction a c).val, ← mul_assoc _ (S.correction a c).val, ← Subgroup.coe_mul, S.cocycle a c d,
      mul_comm (D.action a (S.correction c d)), Subgroup.coe_mul]
    simp only [mul_assoc]
    rfl
  · intro x
    apply S.label.injective
    rw [label_mul,label_one,map_one,one_correction,Subgroup.coe_one,one_mul,one_mul]
  · intro x
    apply S.label.injective
    let u := S.correction (D.q (S.label x))⁻¹ (D.q (S.label x))
    have e : S.label x⁻¹ = u.val⁻¹ * (S.label x)⁻¹ := rfl
    rw [label_mul,e,map_mul,map_inv,q_subgroup,inv_one,one_mul,map_inv,inv_mul_cancel_right,
      mul_inv_cancel,label_one]

/-- Both groups contain the same copy of the abelian normal subgroup. -/
def inclusion : D.A →* (T) :=
  MonoidHom.mk' (fun a => S.label.symm a.val) (by
    intro a c
    apply S.label.injective
    rw [label_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      q_subgroup,one_correction,Subgroup.coe_one,one_mul,Subgroup.coe_mul])

theorem label_inclusion (a : D.A) : S.label (S.inclusion a) = a.val := rfl

end System
end Datum
end CatLib.Isocategorical
