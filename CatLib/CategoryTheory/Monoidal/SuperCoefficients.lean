/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:27:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OddLineCoherence
public import CatLib.CategoryTheory.Monoidal.LineCharacter

/-! # Reduction to even scalars

A morphism between lines of different parity has tensor square zero.
Consequently any composite or tensor product with such a factor has
zero residue, even when the resulting morphism preserves parity.
This is why forgetting odd scalar coefficients respects both products.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace OddLine
open BraidedCategory Preadditive

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [MonoidalPreadditive C] {L : C} (u : OddLine L)
    {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    {K : Type*} [Field K] [Algebra k K] (t : UnitCharacter k C K)
    {a b c d : Bool}

/-- Evaluate an even coefficient and kill an odd coefficient. -/
def eval : (line L a ⟶ line L b) →ₗ[k] K :=
  if e : a = b then e ▸ t.value (u.invertible a) else 0

theorem eval_same (f : line L a ⟶ line L a) :
    u.eval t f = t.value (u.invertible a) f := by
  simp [eval]

theorem eval_zero_of_ne (e : a ≠ b) (f : line L a ⟶ line L b) : u.eval t f = 0 := by
  simp [eval, e]

@[simp] theorem eval_id (a : Bool) : u.eval t (𝟙 (line L a)) = 1 := by
  rw [eval_same, UnitCharacter.value_id]

theorem eval_zero_of_tensor_square (f : line L a ⟶ line L b) (hf : f ⊗ₘ f = 0) :
    u.eval t f = 0 := by
  by_cases e : a = b
  · subst b
    let h := u.invertible a
    have q := t.value_tensor h h (h.tensor h) (Iso.refl _) f f
    rw [hf, zero_comp, comp_zero, map_zero] at q
    rw [eval_same]
    exact mul_self_eq_zero.mp q.symm
  · exact u.eval_zero_of_ne t e f

variable [CharZero k]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k u in
/-- Interchanging two copies of an odd coefficient negates their square. -/
theorem cross_square (e : a ≠ b) (f : line L a ⟶ line L b) :
    f ⊗ₘ f = 0 := by
  have neg : f ⊗ₘ f = -(f ⊗ₘ f) := by
    have q := braiding_naturality f f
    cases a <;> cases b <;> try exact absurd rfl e
    · simpa [line,u.sign,braiding_tensorUnit_left,unitors_equal,unitors_inv_equal] using q.symm
    · simpa [line,u.sign,braiding_tensorUnit_left,unitors_equal,unitors_inv_equal] using q
  have z : (2 : k) • (f ⊗ₘ f) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp neg
  exact (smul_eq_zero.mp z).resolve_left two_ne_zero

theorem eval_comp (f : line L a ⟶ line L b) (g : line L b ⟶ line L c) :
    u.eval t (f ≫ g) = u.eval t f * u.eval t g := by
  by_cases h : a = b
  · subst b
    by_cases e : a = c
    · subst c
      rw [eval_same,eval_same,eval_same,UnitCharacter.value_comp]
    · rw [eval_zero_of_ne u t e,eval_zero_of_ne u t e g,mul_zero]
  · rw [eval_zero_of_ne u t h f,zero_mul]
    apply u.eval_zero_of_tensor_square t
    rw [← tensorHom_comp_tensorHom,u.cross_square (k := k) h,zero_comp]

theorem eval_tensor (f : line L a ⟶ line L b) (g : line L c ⟶ line L d) :
    u.eval t ((u.mulIso a c).inv ≫ (f ⊗ₘ g) ≫ (u.mulIso b d).hom) =
      u.eval t f * u.eval t g := by
  by_cases e : a = b ∧ c = d
  · obtain ⟨rfl,rfl⟩ := e
    rw [eval_same,eval_same,eval_same]
    exact t.value_tensor _ _ _ _ f g
  have odd : (f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g) = 0 ∧ u.eval t f * u.eval t g = 0 := by
    rcases not_and_or.mp e with h|h
    · simp [u.cross_square (k := k) h f, u.eval_zero_of_ne t h f]
    · simp [u.cross_square (k := k) h g, u.eval_zero_of_ne t h g]
  rw [odd.2]
  apply u.eval_zero_of_tensor_square t
  have z : (f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g) = 0 := by
    rw [← Category.comp_id ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)), ← tensorμ_tensorδ _ _ _ _,
      ← Category.assoc, tensorμ_natural, odd.1, comp_zero, zero_comp]
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, z, zero_comp, comp_zero]

end OddLine
end CatLib
