/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:09:40 +08:00
-/
module

public import CatLib.GroupTheory.AffineDegree
public import CatLib.GroupTheory.PSL2Split

/-! # A sharper affine bound in the presence of a fixed point

The common fixed points of the translations form an invariant set.
Removing it gives a strict improvement whenever the characteristic
does not divide the permutation degree.
-/

public section
namespace CatLib

/-- Apply the affine degree estimate to the complement of the fixed
points of all translations. -/
theorem AffineDegree.card_moving {E Ω T : Type*} [Field E] [Finite E]
    [Group T] [IsMulCommutative T] [Finite Ω] [MulAction T Ω]
    (U : E → Ω → Ω) (zero : ∀ x, U 0 x = x)
    (add : ∀ a b x, U (a+b) x = U a (U b x))
    (scale : ∀ t : T, t ≠ 1 → ∃ r : E, r ≠ 1 ∧ ∀ a x, t • U a x = U (r*a) (t • x))
    (moved : ∃ (x : Ω) (u : E), U u x ≠ x) :
    Nat.card T < Nat.card {x : Ω // ∃ u : E, U u x ≠ x} := by
  let M := {x : Ω // ∃ u : E, U u x ≠ x}
  have tr (u : E) (x : M) : ∃ v, U v (U u x.val) ≠ U u x.val := by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨v,fun e => hv ?_⟩
    rw [← add, add_comm, add] at e
    simpa only [← add, ← add_assoc, zero_add, neg_add_cancel, zero] using congrArg (U (-u)) e
  have dil (t : T) (x : M) : ∃ v, U v (t • x.val) ≠ t • x.val := by
    obtain ⟨v,hv⟩ := x.property
    by_cases h : t = 1
    · exact ⟨v,by simpa [h] using hv⟩
    obtain ⟨r,_,e⟩ := scale t h
    exact ⟨r*v,fun eq => hv (MulAction.injective t ((e _ _).trans eq))⟩
  let : MulAction T M := {
    smul t x := ⟨t • x.val,dil t x⟩
    one_smul x := Subtype.ext (one_smul T x.val)
    mul_smul a b x := Subtype.ext (mul_smul a b x.val) }
  have low : Nat.card T < Nat.card M := by
    apply AffineDegree.card_lt (fun a x => (⟨U a x.val,tr a x⟩ : M))
    · exact fun x => Subtype.ext (zero x.val)
    · exact fun a b x => Subtype.ext (add a b x.val)
    · intro t ht
      obtain ⟨r,ne,e⟩ := scale t ht
      exact ⟨r,ne,fun a x => Subtype.ext (e a x.val)⟩
    · obtain ⟨x,u,h⟩ := moved
      exact ⟨⟨x,u,h⟩,u,fun e => h (congrArg Subtype.val e)⟩
  exact low

/-- Each common fixed point costs at least one extra permutation point. -/
theorem AffineDegree.card_succ_lt {E Ω T : Type*} [Field E] [Finite E]
    [Group T] [IsMulCommutative T] [Finite Ω] [MulAction T Ω]
    (U : E → Ω → Ω) (zero : ∀ x, U 0 x = x)
    (add : ∀ a b x, U (a+b) x = U a (U b x))
    (scale : ∀ t : T, t ≠ 1 → ∃ r : E, r ≠ 1 ∧ ∀ a x, t • U a x = U (r*a) (t • x))
    (moved : ∃ (x : Ω) (u : E), U u x ≠ x) (fixed : ∃ y, ∀ a, U a y = y) :
    Nat.card T + 1 < Nat.card Ω := by
  let M := {x : Ω // ∃ u : E, U u x ≠ x}
  have low : Nat.card T < Nat.card M := AffineDegree.card_moving U zero add scale moved
  obtain ⟨y,hy⟩ := fixed
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite M
  have high : Nat.card M < Nat.card Ω := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_of_notMem (fun x : M => x.val) Subtype.val_injective (b := y)
    rintro ⟨⟨x,u,h⟩,rfl⟩
    exact h (hy u)
  omega

namespace PSL2Prime
open Subgroup
open scoped MatrixGroups

variable {E : Type*} [Field E] [Finite E]

/-- A proper subgroup of PSL₂ whose index is coprime to the field order
has index at least the split torus order plus two. -/
theorem split_order_succ_lt_index (hE : 4 ≤ Nat.card E) (J : Subgroup PSL(2,E))
    (proper : J ≠ ⊤) (cop : (Nat.card E).Coprime J.index) :
    Nat.card (splitTorus E) + 1 < J.index := by
  let Ω := PSL(2,E) ⧸ J
  let U (a : E) (x : Ω) := translation a • x
  apply AffineDegree.card_succ_lt (T := splitTorus E) U
  · intro x
    simp [U, translation_zero]
  · intro a b x
    simp [U, translation_add, mul_smul]
  · intro t nt
    obtain ⟨r,nr,e⟩ := split_scales t nt
    refine ⟨r,nr,fun a x => ?_⟩
    change (t : PSL(2,E)) • translation a • x = translation (r*a) • (t : PSL(2,E)) • x
    rw [← mul_smul, e, mul_smul]
  · obtain ⟨x,ne⟩ := moves_coset hE J proper translation_one_ne
    exact ⟨x,1,ne⟩
  · let := Fintype.ofFinite E
    obtain ⟨p,_,n,hp,card⟩ := FiniteField.card' E
    rw [← Nat.card_eq_fintype_card] at card
    have : Fact p.Prime := ⟨hp⟩
    have pg : IsPGroup p (Multiplicative E) := IsPGroup.of_card (n := n.val) card
    have nd : ¬ p ∣ Nat.card Ω := hp.coprime_iff_not_dvd.mp
      (cop.of_dvd_left (by rw [card]; exact dvd_pow_self _ n.ne_zero))
    let f : Multiplicative E →* PSL(2,E) := {
      toFun x := translation x.toAdd
      map_one' := translation_zero
      map_mul' a b := translation_add _ _ }
    let := MulAction.compHom Ω f
    obtain ⟨x,hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card Ω nd
    exact ⟨x,fun a => MulAction.mem_fixedPoints.mp hx (Multiplicative.ofAdd a)⟩

end PSL2Prime
end CatLib
