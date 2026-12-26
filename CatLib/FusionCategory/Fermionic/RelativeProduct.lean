/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:59:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Torsor
public import CatLib.QuantumTopology.RelativeProduct
public import Mathlib.Algebra.Group.TransferInstance

/-! # The relative product realizes the Ising action

The sixteen classes over super vector spaces form a cyclic group under
gluing. Its action on marked extensions of an arbitrary super-modular
category agrees with translation in the Witt fibre.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Extension
open QuantumTopology
set_option backward.isDefEq.respectTransparency false

variable {B : SuperWitt.Model ℂ}

/-- Recognize the actual gluing relation, including both induction functors,
by addition in the ordinary Witt group. -/
theorem relativeProduct_iff (M : Extension B) (N : Extension (SuperWitt.sVec ℂ))
    (Z : Extension B) :
    RelativeProduct M N Z ↔ Witt.classOf M.X + Witt.classOf N.X = Witt.classOf Z.X := by
  refine ⟨relativeProduct_witt M N Z, fun e => ?_⟩
  obtain ⟨U, h⟩ := exists_relativeProduct M N
  exact h.of_over ((over_iff U.minimal Z.minimal).mpr ((relativeProduct_witt M N U h).symm.trans e))

/-- Super-vector-space extensions as the kernel of base change. -/
def kernelEquiv : Classes (SuperWitt.sVec ℂ) ≃ (SuperWitt.baseChange ℂ).ker :=
  (fiberEquiv _).trans {
    toFun := fun x => ⟨x.val, AddMonoidHom.mem_ker.mpr (x.property.trans SuperWitt.sVec_zero)⟩
    invFun := fun x => ⟨x.val, (AddMonoidHom.mem_ker.mp x.property).trans SuperWitt.sVec_zero.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

instance : AddCommGroup (Classes (SuperWitt.sVec ℂ)) := kernelEquiv.addCommGroup

/-- The group isomorphism whose generator is the Ising class. -/
def isingIndex : Classes (SuperWitt.sVec ℂ) ≃+ ZMod 16 :=
  kernelEquiv.addEquiv.trans SuperWitt.isingEquiv.symm

theorem witt_isingIndex (g : Classes (SuperWitt.sVec ℂ)) :
    (SuperWitt.isingEquiv (isingIndex g)).val = witt g :=
  congrArg Subtype.val (SuperWitt.isingEquiv.apply_symm_apply (kernelEquiv g))

/-- Gluing a marked extension of the symmetric centre to a marked extension
of the base. No origin in the target torsor has to be chosen. -/
def glue (x : Classes B) (g : Classes (SuperWitt.sVec ℂ)) : Classes B :=
  isingIndex g +ᵥ x

@[simp] theorem witt_glue (x : Classes B) (g : Classes (SuperWitt.sVec ℂ)) :
    witt (glue x g) = witt x + witt g :=
  (witt_shift (isingIndex g) x).trans (congrArg _ (witt_isingIndex g))

/-- The quotient operation is exactly the categorical relative product. -/
theorem glue_eq_iff (M : Extension B) (N : Extension (SuperWitt.sVec ℂ))
    (Z : Extension B) : glue M.cls N.cls = Z.cls ↔ RelativeProduct M N Z := by
  rw [← witt_injective.eq_iff, witt_glue, witt_cls, witt_cls, witt_cls, relativeProduct_iff]

theorem glue_eq_add (x g : Classes (SuperWitt.sVec ℂ)) : glue x g = x + g := by
  apply witt_injective
  rw [witt_glue]
  exact (congrArg Subtype.val (map_add kernelEquiv.addEquiv x g)).symm

theorem add_eq_iff (M N Z : Extension (SuperWitt.sVec ℂ)) :
    M.cls + N.cls = Z.cls ↔ RelativeProduct M N Z := by
  rw [← glue_eq_add, glue_eq_iff]

@[simp] theorem glue_zero (x : Classes B) : glue x 0 = x := by
  rw [glue, map_zero, zero_vadd]

theorem glue_assoc (x : Classes B) (g h : Classes (SuperWitt.sVec ℂ)) :
    glue (glue x g) h = glue x (glue g h) := by
  rw [glue_eq_add]
  simp only [glue, map_add, add_comm (isingIndex g), add_vadd]

/-- For a fixed marked extension every other one is its gluing with a
unique extension of the symmetric centre. -/
def glueEquiv (x : Classes B) : Classes (SuperWitt.sVec ℂ) ≃ Classes B :=
  isingIndex.toEquiv.trans (Equiv.vaddConst x)

@[simp] theorem glueEquiv_apply (x : Classes B) (g : Classes (SuperWitt.sVec ℂ)) :
    glueEquiv x g = glue x g := rfl

theorem glue_iff_difference (x y : Classes B) (g : Classes (SuperWitt.sVec ℂ)) :
    glue x g = y ↔ isingIndex g = y -ᵥ x :=
  (Equiv.vaddConst x).eq_symm_apply.symm

end CatLib.Fermionic.Extension
