/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:10:35 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Field.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Degree bounds for affine permutation actions

A finite group T of nontrivial dilations normalizing an additive
translation group on a finite set Ω has order less than |Ω| if the
translations act nontrivially. The argument uses only the orbits of
the translations, allowing the ambient permutation action to be arbitrary.
-/

public section
namespace CatLib.AffineDegree

variable {F Ω T : Type*} [Field F] [Finite F] [Group T] [IsMulCommutative T]
    [Finite Ω] [MulAction T Ω] (U : F → Ω → Ω)
    (zero : ∀ x, U 0 x = x) (add : ∀ a b x, U (a+b) x = U a (U b x))
    (scale : ∀ t : T, t ≠ 1 → ∃ r : F, r ≠ 1 ∧ ∀ a x, t • U a x = U (r*a) (t • x))

omit [Finite Ω] [IsMulCommutative T] in
include zero add scale in
/-- A nonidentity dilation fixes at most one point in each orbit of
the translations. Multiplication by r−1 preserves the additive
stabilizer of a fixed point, hence permutes it by finiteness. -/
private theorem unique_fixed {t : T} (nt : t ≠ 1) {x : Ω} (fix : t • x = x)
    (a : F) (h : t • U a x = U a x) : U a x = x := by
  obtain ⟨r, nr, action⟩ := scale t nt
  have iff (b : F) : U ((r-1)*b) x = x ↔ U (r*b) x = U b x := by
    rw [sub_mul, one_mul, sub_eq_neg_add, add]
    constructor
    · intro e
      have := congrArg (U b) e
      simpa only [← add, ← add_assoc, add_neg_cancel, zero_add] using this
    · intro e
      rw [e, ← add, neg_add_cancel, zero]
  let K := {b : F // U b x = x}
  let f : K → K := fun b => ⟨(r-1)*b, (iff b).mpr (by
    exact ((congrArg (U (r*b)) fix).symm.trans (action b x).symm).trans
      ((congrArg (fun y => t • y) b.2).trans (fix.trans b.2.symm)))⟩
  have inj : Function.Injective f := fun b c e =>
    Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr nr) (congrArg Subtype.val e))
  rw [action, fix] at h
  obtain ⟨b, e⟩ := Finite.surjective_of_injective inj ⟨(r-1)*a, (iff a).mpr h⟩
  have eq : (b : F) = a :=
    mul_left_cancel₀ (sub_ne_zero.mpr nr) (congrArg Subtype.val e)
  exact eq ▸ b.2

omit [IsMulCommutative T] in
private theorem orbit_surjective (bound : Nat.card Ω ≤ Nat.card T) (x : Ω)
    (free : ∀ t : T, t • x = x → t = 1) :
    Function.Surjective (fun t : T => t • x) := by
  have inj : Function.Injective (fun t : T => t • x) := by
    intro s t h
    apply inv_mul_eq_one.mp
    apply free
    rw [mul_smul, show t • x = s • x from h.symm, inv_smul_smul]
  exact ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, le_antisymm (Nat.card_le_card_of_injective _ inj) bound⟩).2

include zero add scale in
/-- The order of the dilation group is strictly smaller than the
degree of any permutation action with nontrivial translations. -/
theorem card_lt (moved : ∃ (x : Ω) (u : F), U u x ≠ x) :
    Nat.card T < Nat.card Ω := by
  by_contra! bound
  obtain ⟨x, u, hx⟩ := moved
  -- A nontrivial dilation stabilizes the translation orbit.
  have hit : ∃ (t : T) (a : F), t ≠ 1 ∧ t • x = U a x := by
    by_contra! no
    have free : ∀ t : T, t • x = x → t = 1 := by
      intro t ht
      by_contra nt
      exact no t 0 nt (ht.trans (zero x).symm)
    obtain ⟨t, ht⟩ := orbit_surjective bound x free (U u x)
    exact no t u (by rintro rfl; exact hx (ht.symm.trans (one_smul T x))) ht
  obtain ⟨t,a,nt,ht⟩ := hit
  obtain ⟨r,nr,tr⟩ := scale t nt
  -- Translate the base point to the unique fixed point of t.
  let b := a / (1-r)
  let z := U b x
  have fix : t • z = z := by
    have e : r*b + a = b := by
      have e : (1-r)*b = a := mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm nr))
      rw [sub_mul, one_mul] at e
      exact add_comm _ _ |>.trans ((sub_eq_iff_eq_add.mp e).symm)
    unfold z
    rw [tr, ht, ← add, e]
  have move : U u z ≠ z := by
    intro h
    have h' := congrArg (U (-b)) h
    unfold z at h'
    rw [← add u, add_comm u b, add b u, ← add (-b), ← add (-b),
      neg_add_cancel, zero, zero] at h'
    exact hx h'
  -- Every other point in this orbit has trivial T-stabilizer.
  have free (s : T) (e : s • U u z = U u z) : s = 1 := by
    by_contra ns
    obtain ⟨d, -, sd⟩ := scale s ns
    have eq : s • z = U (-(d*u)+u) z := by
      rw [add, ← e, sd u z, ← add (-(d*u)), neg_add_cancel, zero]
    have fixed : t • (s • z) = s • z := by rw [← mul_smul, mul_comm' t s, mul_smul, fix]
    rw [eq] at fixed
    have st := eq.trans (unique_fixed U zero add scale nt fix _ fixed)
    exact move (unique_fixed U zero add scale ns st u e)
  obtain ⟨s, hs⟩ := orbit_surjective bound (U u z) free z
  change s • U u z = z at hs
  apply nt
  apply free
  apply MulAction.injective s
  change s • t • U u z = s • U u z
  rw [← mul_smul, mul_comm' s t, mul_smul, hs, fix]

end CatLib.AffineDegree
