/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:51:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlgebraicDerivations
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Detecting a nonconstant trace on an irreducible family

A derivation of the function field differentiating one parameter need
not preserve the coordinate ring. Clearing a single denominator on a
finite set of algebra generators produces a derivation of the ring.
It can then be evaluated at every member of the family.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External

open scoped nonZeroDivisors
open IntermediateField

variable {k R : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [Algebra k R] [Algebra.FiniteType k R]

omit [CharZero k] [IsDomain R] in
private theorem clear_derivation {L : Type} [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra k L] [IsScalarTower k R L] (D : Derivation ℤ L L)
    (hc : ∀ z : k, D (algebraMap k L z) = 0) :
    ∃ (r : R⁰) (d : Derivation ℤ R R),
      ∀ a, algebraMap R L (d a) = algebraMap R L r * D (algebraMap R L a) := by
  let ι := algebraMap R L
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k R).out
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples R⁰ s (fun a => D (ι a))
  have h (a : R) : ∃ b : R, ι b = ι r * D (ι a) := by
    have ha : a ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b,hb⟩ := hr x hx
      exact ⟨b,hb.trans (Algebra.smul_def _ _)⟩
    | algebraMap z =>
      refine ⟨0,?_⟩
      unfold ι
      rw [map_zero, ← IsScalarTower.algebraMap_apply, hc, mul_zero]
    | add x y _ _ hx hy =>
      obtain ⟨b,hb⟩ := hx
      obtain ⟨c,hc⟩ := hy
      exact ⟨b+c,by rw [map_add,map_add,map_add,hb,hc,mul_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨b,hb⟩ := hx
      obtain ⟨c,hc⟩ := hy
      refine ⟨x*c + y*b,?_⟩
      rw [map_add,map_mul,map_mul,hb,hc,map_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
      ring
  choose d hd using h
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  let e : R →+ R := {
    toFun := d
    map_zero' := hinj (by simp [hd])
    map_add' := fun x y => hinj (by rw [hd,map_add,map_add,map_add,hd,hd,mul_add]) }
  have prod (x y : R) : e.toIntLinearMap (x*y) =
      x • e.toIntLinearMap y + y • e.toIntLinearMap x := by
    change d (x*y) = x * d y + y * d x
    apply hinj
    rw [hd,map_add,map_mul ι x y,D.leibniz,smul_eq_mul,smul_eq_mul,map_mul ι,map_mul ι,hd,hd]
    ring
  exact ⟨r,Derivation.mk' e.toIntLinearMap prod,hd⟩

/-- The common constants of the ℤ-derivations on a finite type
domain over an algebraically closed field of characteristic zero belong
to the ground field. It suffices to test derivations killing that field. -/
theorem constant_of_derivations [IsAlgClosed k] (x : R)
    (h : ∀ d : Derivation ℤ R R, (∀ z : k, d (algebraMap k R z) = 0) → d x = 0) :
    ∃ c : k, algebraMap k R c = x := by
  let L := FractionRing R
  let ι := algebraMap R L
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have a : IsAlgebraic k (ι x) := by
    by_contra ht
    obtain ⟨D,hx,hc⟩ := field_derivation ht
    obtain ⟨r,d,hd⟩ := clear_derivation (R := R) D hc
    have hz (z : k) : d (algebraMap k R z) = 0 := by
      apply hinj
      unfold ι
      rw [hd,← IsScalarTower.algebraMap_apply,hc,mul_zero,map_zero]
    have e := hd x
    change ι (d x) = ι r * D (ι x) at e
    rw [h d hz,hx,mul_one,map_zero] at e
    exact mem_nonZeroDivisors_iff_ne_zero.mp r.property (hinj (e.symm.trans (map_zero ι).symm))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have hm : ι x ∈ k⟮ι x⟯ := mem_adjoin_simple_self _ _
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮ι x⟯] at hm
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨c,hinj ((IsScalarTower.algebraMap_apply k R L c).symm.trans hc)⟩

end CatLib.Frobenius.External
