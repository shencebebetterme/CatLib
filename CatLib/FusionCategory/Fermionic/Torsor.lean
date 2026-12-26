/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:44:36 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.MarkedCount
public import Mathlib.Algebra.Torsor.Basic

/-! # The canonical sixteen-fold action on marked extensions

The Witt fiber has a simply transitive action by the kernel of base change.
Using the class of the chosen Ising model as generator fixes the sign of
the identification with `ZMod 16`. No origin is needed to define the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Extension
variable {B : SuperWitt.Model ℂ}

/-- A marked extension is determined by its Witt lift. -/
def fiberEquiv (B : SuperWitt.Model ℂ) : Classes B ≃ Fiber B :=
  Equiv.ofBijective toFiber (bijective B)

/-- Translate an extension by a multiple of the Ising class. -/
def shift (n : ZMod 16) (x : Classes B) : Classes B :=
  (fiberEquiv B).symm ⟨witt x + (SuperWitt.isingEquiv n).val, by
    rw [map_add, baseChange_witt, AddMonoidHom.mem_ker.mp (SuperWitt.isingEquiv n).property,
      add_zero]⟩

theorem witt_shift (n : ZMod 16) (x : Classes B) :
    witt (shift n x) = witt x + (SuperWitt.isingEquiv n).val :=
  congrArg Subtype.val ((fiberEquiv B).apply_symm_apply _)

/-- The unique Ising exponent taking the second class to the first. -/
def difference (x y : Classes B) : ZMod 16 :=
  SuperWitt.isingEquiv.symm ⟨witt x - witt y, by
    rw [AddMonoidHom.mem_ker, map_sub, baseChange_witt, baseChange_witt, sub_self]⟩

theorem ising_difference (x y : Classes B) :
    (SuperWitt.isingEquiv (difference x y)).val = witt x - witt y :=
  congrArg Subtype.val (SuperWitt.isingEquiv.apply_symm_apply _)

instance : AddTorsor (ZMod 16) (Classes B) where
  vadd := shift
  vsub := difference
  zero_vadd x := witt_injective (by
    change witt (shift 0 x) = _
    rw [witt_shift, map_zero, AddSubgroup.coe_zero, add_zero])
  add_vadd m n x := witt_injective (by
    change witt (shift (m + n) x) = witt (shift m (shift n x))
    rw [witt_shift, witt_shift, witt_shift, map_add, AddSubgroup.coe_add, add_comm
      (SuperWitt.isingEquiv m).val, add_assoc])
  vsub_vadd' x y := witt_injective (by
    change witt (shift (difference x y) y) = _
    rw [witt_shift, ising_difference, add_comm, sub_add_cancel])
  vadd_vsub' n x := SuperWitt.isingEquiv.injective (Subtype.ext (by
    change (SuperWitt.isingEquiv (difference (shift n x) x)).val = _
    rw [ising_difference, witt_shift, add_sub_cancel_left]))

@[simp] theorem witt_vadd (n : ZMod 16) (x : Classes B) :
    witt (n +ᵥ x) = witt x + n.val • Witt.classOf Ising.model :=
  (witt_shift n x).trans (congrArg _ (SuperWitt.isingEquiv_val n))

theorem witt_vsub (x y : Classes B) :
    witt x - witt y = (x -ᵥ y : ZMod 16).val • Witt.classOf Ising.model :=
  (ising_difference x y).symm.trans (SuperWitt.isingEquiv_val _)

/-- Choosing one marked extension numbers all the others by the sixteen residues. -/
def enumerate (M : Extension B) : ZMod 16 ≃ Classes B := Equiv.vaddConst M.cls

@[simp] theorem enumerate_zero (M : Extension B) : enumerate M 0 = M.cls :=
  zero_vadd (ZMod 16) M.cls

@[simp] theorem witt_enumerate (M : Extension B) (n : ZMod 16) :
    witt (enumerate M n) = Witt.classOf M.X + n.val • Witt.classOf Ising.model :=
  witt_vadd _ _

end CatLib.Fermionic.Extension
