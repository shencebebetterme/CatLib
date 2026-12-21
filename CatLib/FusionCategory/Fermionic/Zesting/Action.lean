/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:19:58 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.TwoSteps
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
  have q := four_iterates (B := B)
  have e : Realizes 8 1 1 B := by simpa only [neg_mul_neg,one_mul] using q.add q
  induction x using Quotient.ind with
  | _ M =>
    obtain ⟨N,⟨s⟩,h⟩ := e M
    exact h.trans s.trivial.symm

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

end Marked
end CatLib.Fermionic.Zest