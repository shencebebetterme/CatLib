/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:19:58 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.TwoSteps
public import CatLib.FusionCategory.Fermionic.Zesting.Classification
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # The free order-eight action on marked modular closures -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ}
namespace Marked

def Realizes (n : ℕ) (a v : ℂ) (B : SuperWitt.Model ℂ) : Prop :=
  ∀ M : Marked B, ∃ N : Marked B, Nonempty (Shift M N a v) ∧ zest^[n] M.cls = N.cls

theorem Realizes.add {m n : ℕ} {a v b w : ℂ} (x : Realizes m a v B) (y : Realizes n b w B) :
    Realizes (n+m) (a*b) (v*w) B := by
  intro M
  obtain ⟨N,⟨s⟩,h⟩ := x M
  obtain ⟨Q,⟨t⟩,k⟩ := y N
  exact ⟨Q,⟨s.comp t⟩,by rw [Function.iterate_add_apply,h,k]⟩

theorem two_iterates : Realizes 2 (-1) (-Complex.I) B :=
  fun M => ⟨M.step.step,M.two_shift,rfl⟩

theorem four_iterates : Realizes 4 1 (-1) B := by
  have q := two_iterates (B := B)
  simpa only [neg_mul_neg,one_mul,Complex.I_mul_I] using q.add q

/-- The eighth iterate returns to the same closure by a braided equivalence
with a monoidal comparison of the embeddings of the base. -/
theorem periodic (x : Classes B) : Function.IsPeriodicPt zest 8 x := by
  apply invariant_injective
  rw [invariant_iterate, primitive.pow_eq_one, one_mul]

instance action : AddAction (ZMod 8) (Classes B) where
  vadd n x := zest^[n.val] x
  zero_vadd _ := rfl
  add_vadd a b x := by
    change zest^[(a+b).val] x = zest^[a.val] (zest^[b.val] x)
    rw [ZMod.val_add,(periodic x).iterate_mod_apply,Function.iterate_add_apply]

theorem generator (x : Classes B) : (1 : ZMod 8) +ᵥ x = zest x := rfl

/-- The action is free, even after testing only the positive central charge. -/
instance free : IsCancelVAdd (ZMod 8) (Classes B) where
  right_cancel' a b x e := by
    have t : (⟨a.val,a.val_lt⟩ : Fin 8) = ⟨b.val,b.val_lt⟩ := eight_distinct x e
    exact ZMod.val_injective 8 (congrArg Fin.val t)

/-- Inclusion of the even residues in the full Ising cycle. -/
def even : ZMod 8 →+ ZMod 16 where
  toFun n := 2 * (n.val : ZMod 16)
  map_zero' := rfl
  map_add' := by decide

theorem forget_action (n : ZMod 8) (x : Classes B) :
    forget (n +ᵥ x) = even n +ᵥ forget x :=
  forget_iterate n.val x

theorem even_injective : Function.Injective even := by
  change ∀ ⦃x y : ZMod 8⦄, even x = even y → x = y
  decide

/-- Two marked unitary closures are in the same zesting orbit precisely
when their relative Ising exponent is even. -/
theorem orbit_iff (x y : Classes B) :
    (∃ n : ZMod 8, n +ᵥ x = y) ↔ (forget y -ᵥ forget x : ZMod 16).val % 2 = 0 := by
  have h : ∀ m : ZMod 16, (∃ n : ZMod 8, even n = m) ↔ m.val % 2 = 0 := by decide
  rw [← h]
  exact exists_congr fun n => by
    rw [← forget_injective.eq_iff, forget_action]
    exact (Equiv.vaddConst (forget x)).eq_symm_apply.symm

end Marked
end CatLib.Fermionic.Zest
