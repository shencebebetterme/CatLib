/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:00:22 +08:00
-/
module

public import CatLib.RepresentationTheory.ProjectiveIrrep

/-! # Changing the lifts of a projective irreducible representation -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveIrrep
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Group H] {α β : H → H → kˣ}

/-- A normalized one-cochain taking a multiplier α to β. -/
structure Gauge (α β : H → H → kˣ) where
  val : H → kˣ
  one : val 1 = 1
  mul (x y : H) : val y * val x * α x y = β x y * val (x*y)

namespace Gauge
variable (b : Gauge α β)

def symm : Gauge β α where
  val x := (b.val x)⁻¹
  one := by rw [b.one, inv_one]
  mul x y := by
    rw [← mul_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,b.mul,mul_inv_cancel_right]

def action (P : ProjectiveIrrep α) : ProjectiveRightAction β P.space where
  act x := (P.action.act x).trans (LinearEquiv.smulOfUnit (b.val x))
  one v := by
    change (b.val 1 : k) • P.action.act 1 v = v
    rw [b.one,Units.val_one,one_smul,P.action.one]
  comp x y v := by
    change (b.val y : k) • P.action.act y ((b.val x : k) • P.action.act x v) =
      (β x y : k) • (b.val (x*y) : k) • P.action.act (x*y) v
    rw [map_smul,P.action.comp,smul_smul,smul_smul,smul_smul,
      ← Units.val_mul,← Units.val_mul,b.mul,Units.val_mul]

def change (P : ProjectiveIrrep α) : ProjectiveIrrep β where
  space := P.space
  action := b.action P
  irreducible := by
    refine ⟨P.irreducible.1,fun U h => P.irreducible.2 U fun x v hv => ?_⟩
    have e := U.smul_mem (b.val x : k)⁻¹ (h x v hv)
    change (b.val x : k)⁻¹ • (b.val x : k) • P.action.act x v ∈ U at e
    rwa [inv_smul_smul₀ (b.val x).ne_zero] at e

def transport {P Q : ProjectiveIrrep α} (e : P.action.IntertwiningEquiv Q.action) :
    (b.change P).action.IntertwiningEquiv (b.change Q).action where
  equiv := e.equiv
  comm x v := by
    change e.equiv ((b.val x : k) • P.action.act x v) = (b.val x : k) • Q.action.act x (e.equiv v)
    rw [map_smul,e.comm]

def descend : ProjectiveIrrepClass α → ProjectiveIrrepClass β :=
  Quotient.map b.change fun _ _ ⟨e⟩ => ⟨b.transport e⟩

theorem cancel : Function.LeftInverse b.symm.descend b.descend := by
  intro P
  induction P using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    refine ⟨⟨LinearEquiv.refl k P.space, fun x v => ?_⟩⟩
    change ((b.val x)⁻¹ : kˣ).val • (b.val x : k) • P.action.act x v = P.action.act x v
    rw [Units.val_inv_eq_inv_val,inv_smul_smul₀ (b.val x).ne_zero]

def equiv : ProjectiveIrrepClass α ≃ ProjectiveIrrepClass β where
  toFun := b.descend
  invFun := b.symm.descend
  left_inv := b.cancel
  right_inv := by
    have e : b.symm.symm = b := by
      cases b
      simp [symm]
    change Function.LeftInverse b.descend b.symm.descend
    simpa only [e] using b.symm.cancel

theorem out (P : ProjectiveIrrepClass α) :
    Nonempty (((b.equiv P).out).action.IntertwiningEquiv (b.change P.out).action) := by
  apply Quotient.exact (s := ProjectiveIrrep.isoSetoid β)
  exact (Quotient.out_eq _).trans (congrArg b.descend (Quotient.out_eq P).symm)

end Gauge

end CatLib.ProjectiveIrrep
