/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:42:20 +08:00
-/
module

public import CatLib.GroupTheory.Octahedral.Frame

/-! # Excluding normal subgroups of orders two and three -/

@[expose] public section
noncomputable section
namespace CatLib.Octahedral
open MulAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G X : Type*} [Group G] [MulAction G X]

namespace Frame
variable {x y u : X} (h : Frame G x y u)
local notation "H" => stabilizer G x
include h

theorem small_normal [Finite G] (N : Subgroup G) [hn : N.Normal] (c : Nat.card N < 4) (g : N) :
    g.val • x = x ∨ g.val • x = y := by
  by_contra! ne
  let f (t : H) : N := ⟨t.val * g.val * t.val⁻¹,hn.conj_mem _ g.property _⟩
  have e (t : H) : (f t).val • x = t.val • (g.val • x) := by
    change (t.val * g.val * t.val⁻¹) • x = _
    rw [mul_smul,show t.val⁻¹ • x=x from (H).inv_mem t.property,mul_smul]
  have inj : Function.Injective f := fun s t a => h.injective ne.1 ne.2 (by
    change s.val • (g.val • x) = t.val • (g.val • x)
    rw [← e,← e,a])
  exact c.not_ge (h.card ▸ Nat.card_le_card_of_injective f inj)

theorem no_three [Finite G] (N : Subgroup G) [N.Normal] (c : Nat.card N = 3) : False := by
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [c]; decide)
  obtain ⟨g,n⟩ := exists_ne (1 : N)
  have p : g^3 = 1 := by simpa only [c] using (pow_card_eq_one' (x := g))
  have q : g.val ^ 3 = 1 := congrArg Subtype.val p
  have t : g.val • x = x := by
    have v := h.small_normal N (by omega)
    rcases v g with e|e
    · exact e
    have a : g.val • (g.val • x) = x ∨ g.val • (g.val • x) = g.val • x := by
      rw [← mul_smul,e]
      exact v (g*g)
    rcases a with a|a
    · have b : g.val^3 • x=x := by rw [q,one_smul]
      rwa [pow_succ',pow_two,mul_smul,mul_smul,a] at b
    exact MulAction.injective _ a
  have r : g.val ^ 2 = 1 := congrArg Subtype.val (h.square ⟨_,t⟩)
  rw [pow_succ,r,one_mul] at q
  exact n (Subtype.ext q)

variable [IsPretransitive G X]
omit [IsPretransitive G X] in
theorem even_fixed [Fintype X] {g : G} (t : g • x=x) :
    Equiv.Perm.sign (toPermHom G X g) = 1 := by
  by_cases e : g=1
  · rw [e,map_one,map_one]
  have r : g^2 = 1 := congrArg Subtype.val (h.square ⟨_,t⟩)
  have c : Nat.card (Function.fixedPoints (toPermHom G X g)) = 2 := by
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⟨x,t⟩,⟨y,h.opposite g t⟩,fun n => h.xy (congrArg Subtype.val n),?_⟩
    ext a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true,Subtype.ext_iff]
    by_contra! ne
    exact e (h.regular _ ne.1 ne.2 g t a.property)
  rw [Equiv.Perm.sign_of_pow_two_eq_one (by rw [← map_pow,r,map_one]),
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,h.six,c]
  decide

theorem even [Fintype X] {g : G} (a : X) (t : g • a=a) :
    Equiv.Perm.sign (toPermHom G X g) = 1 := by
  obtain ⟨v,rfl⟩ := exists_smul_eq G x a
  have e := h.even_fixed (g := v⁻¹*g*v) (by rw [mul_smul,mul_smul,t,inv_smul_smul])
  simp only [map_mul,map_inv] at e
  rw [mul_comm _ (Equiv.Perm.sign (toPermHom G X v)),mul_inv_cancel_left] at e
  exact e

theorem no_two [Finite G] (N : Subgroup G) [hn : N.Normal] (c : Nat.card N = 2) : False := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by rw [h.six]; decide)
  let := Fintype.ofFinite X
  obtain ⟨g,n,unique⟩ := (Nat.card_eq_two_iff' (1 : N)).mp c
  have nz : g.val ≠ 1 := fun e => n (Subtype.ext e)
  have central (t : G) : t*g.val = g.val*t := by
    have p : t*g.val*t⁻¹ ≠ 1 := by
      rw [ne_eq,mul_inv_eq_iff_eq_mul,one_mul]
      exact fun e => nz (mul_left_cancel (e.trans (mul_one _).symm))
    have e := unique ⟨_,hn.conj_mem _ g.property t⟩ (fun w => p (congrArg Subtype.val w))
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)
  have fixed (w : X) : g.val • w ≠ w := by
    intro a
    have all (b : X) : g.val • b=b := by
      obtain ⟨v,rfl⟩ := exists_smul_eq G w b
      rw [← mul_smul,← central,mul_smul,a]
    exact nz (h.free _ (all x) (all u))
  have no : IsEmpty (Function.fixedPoints (toPermHom G X g.val)) :=
    ⟨fun v => fixed v.val v.property⟩
  have sq : g.val^2=1 := congrArg Subtype.val (show g^2=1 by
    simpa only [c] using (pow_card_eq_one' (x := g)))
  have odd : Equiv.Perm.sign (toPermHom G X g.val) = -1 := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one (by rw [← map_pow,sq,map_one]),
      ← Nat.card_eq_fintype_card,h.six,Fintype.card_eq_zero]
    decide
  have gx := (h.small_normal N (by omega) g).resolve_left (fixed _)
  have gy : g.val • y=x := by rw [← gx,← mul_smul,← pow_two,sq,one_smul]
  obtain ⟨v,vx,vu⟩ := h.full (g.val • u)
    (fun e => h.uy (MulAction.injective _ (e.trans gy.symm)))
    (fun e => h.ux (MulAction.injective _ (e.trans gx.symm)))
  have vv := h.even (g := g.val*v) u (by rw [mul_smul,vu,← mul_smul,← pow_two,sq,one_smul])
  rw [map_mul,map_mul,odd,h.even_fixed vx,mul_one] at vv
  exact (by decide : (-1 : ℤˣ) ≠ 1) vv

end Frame
end CatLib.Octahedral