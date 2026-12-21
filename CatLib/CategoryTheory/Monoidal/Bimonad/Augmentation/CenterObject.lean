/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:54:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.RightFusion
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Central bialgebras as bimonoid objects in the Drinfeld center -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace LaxCentralBialgebra
variable [MonObj H] [ComonObj H] (r : LaxCentralBialgebra H) [∀ X, IsIso (r.s X)]

def inCenter : Center C := ⟨H,⟨fun X => asIso (r.s X),r.tensor,r.natural⟩⟩

instance : MonObj r.inCenter where
  one := ⟨η[H],fun X => (r.one X).trans (assoc _ _ _).symm⟩
  mul := ⟨μ[H],fun X => (r.mul X).trans (by
    change _ = ((α_ H H X).hom ≫ H ◁ r.s X ≫ (α_ H X H).inv ≫ r.s X ▷ H ≫
      (α_ X H H).hom) ≫ X ◁ μ[H]
    simp only [assoc])⟩
  one_mul := Center.ext _ _ (MonObj.one_mul H)
  mul_one := Center.ext _ _ (MonObj.mul_one H)
  mul_assoc := Center.ext _ _ (MonObj.mul_assoc H)

instance : ComonObj r.inCenter where
  counit := ⟨ε[H],fun X => (r.counit X).symm⟩
  comul := ⟨Δ[H],fun X => (r.comul X).symm⟩
  counit_comul := by apply Center.ext; rw [Center.leftUnitor_inv_f]; exact ComonObj.counit_comul H
  comul_counit := by apply Center.ext; rw [Center.rightUnitor_inv_f]; exact ComonObj.comul_counit H
  comul_assoc := Center.ext _ _ (ComonObj.comul_assoc H)

instance : BimonObj r.inCenter where
  mul_comul := by
    apply Center.ext
    simp only [tensorμ,Center.comp_f,Center.whiskerLeft_f,Center.whiskerRight_f,Center.associator_inv_f]
    exact r.mul_comul
  one_comul := by
    apply Center.ext
    rw [MonObj.tensorObj.one_def,Center.comp_f,Center.comp_f,Center.leftUnitor_inv_f]
    exact r.one_comul
  mul_counit := Center.ext _ _ r.mul_counit
  one_counit := Center.ext _ _ r.one_counit

structure Antipode (S : H ⟶ H) : Prop where
  central (X : C) : S ▷ X ≫ r.s X = r.s X ≫ X ◁ S
  left : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H]
  right : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]

variable {r} {S : H ⟶ H} (h : r.Antipode S)

@[instance_reducible] def Antipode.hopf (h : r.Antipode S) : HopfObj r.inCenter where
  antipode := ⟨S,h.central⟩
  antipode_left := Center.ext _ _ h.left
  antipode_right := Center.ext _ _ h.right

include h

theorem Antipode.counit : S ≫ ε[H] = ε[H] := by
  let := h.hopf
  exact congrArg Center.Hom.f (HopfObj.antipode_counit r.inCenter)

theorem Antipode.unit : η[H] ≫ S = η[H] := by
  let := h.hopf
  exact congrArg Center.Hom.f (HopfObj.one_antipode r.inCenter)

theorem Antipode.comul : S ≫ Δ[H] = Δ[H] ≫ r.s H ≫ (S ⊗ₘ S) := by
  let := h.hopf
  exact congrArg Center.Hom.f (HopfObj.antipode_comul r.inCenter)

theorem Antipode.mul : μ[H] ≫ S = (S ⊗ₘ S) ≫ r.s H ≫ μ[H] := by
  let := h.hopf
  exact congrArg Center.Hom.f (HopfObj.mul_antipode r.inCenter)

end LaxCentralBialgebra
end CatLib.Bimonad
