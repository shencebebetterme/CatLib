/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:27:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TestSummands
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Local endomorphism rings before abelianness

A finite dimensional endomorphism algebra with no nontrivial idempotent
is local. Consequently every indecomposable retract of a finite sum
is a retract of one summand. No length assumption is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] [Linear k C]
    {X : C} [FiniteDimensional k (End X)]

include k in
theorem unit_or_nilpotent (i : Indecomposable X) (f : End X) : IsUnit f ∨ IsNilpotent f := by
  obtain ⟨n,a,hn,r,_⟩ := exists_regular_power k f
  have idem : IsIdempotentElem (f^n*a) := by
    change f^n*a*(f^n*a) = f^n*a
    rw [← mul_assoc, r]
  rcases idempotent_trivial i (f^n*a).asHom (congrArg End.asHom idem.eq) with h | h
  · right
    have z : f^n*a = 0 := End.ext h
    rw [z,zero_mul] at r
    exact ⟨n,r.symm⟩
  left
  have one : f^n*a = 1 := End.ext h
  have idem' : IsIdempotentElem (a*f^n) := by
    change a*f^n*(a*f^n) = a*f^n
    rw [← mul_assoc, mul_assoc a, one, mul_one]
  have other : a*f^n = 1 := by
    rcases idempotent_trivial i (a*f^n).asHom (congrArg End.asHom idem'.eq) with u | v
    · have z : a*f^n = 0 := End.ext u
      rw [mul_assoc,z,mul_zero] at r
      apply False.elim
      apply i.1
      rw [IsZero.iff_id_eq_zero]
      have bad : (1 : End X) = 0 := by rw [← one, ← r, zero_mul]
      exact congrArg End.asHom bad
    · exact End.ext v
  exact (isUnit_pow_iff hn).mp ⟨⟨_,a,one,other⟩,rfl⟩

include k in
theorem local_end_of_indecomposable (i : Indecomposable X) : IsLocalRing (End X) where
  exists_pair_ne := ⟨1,0,fun h => i.1 ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h))⟩
  isUnit_or_isUnit_of_add_one := by
    intro a b e
    rcases unit_or_nilpotent k i a with u | z
    · exact Or.inl u
    · right
      rw [show b = 1 - a by rw [← e, add_sub_cancel_left]]
      exact z.isUnit_one_sub

/-- An invertible composite exhibits a retract. -/
noncomputable def retractOfComposite {Y : C} (a : X ⟶ Y) (b : Y ⟶ X) [IsIso (a ≫ b)] :
    Retract X Y where
  i := a
  r := b ≫ inv (a ≫ b)
  retract := by rw [← Category.assoc, IsIso.hom_inv_id]

include k in
theorem retract_of_sum {ι : Type} [Fintype ι] (A : ι → C) [HasBiproduct A]
    (i : Indecomposable X) (r : Retract X (⨁ A)) : ∃ j, Nonempty (Retract X (A j)) := by
  have := local_end_of_indecomposable k i
  let a (j : ι) := r.i ≫ biproduct.π A j
  let b (j : ι) := biproduct.ι A j ≫ r.r
  have e : ∑ j, End.of (a j ≫ b j) = 1 := by
    apply End.ext
    rw [End.sum_asHom, End.one_asHom]
    calc
      _ = r.i ≫ (∑ j, biproduct.π A j ≫ biproduct.ι A j) ≫ r.r := by
        simp only [a, b, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 _ := by rw [biproduct.total, Category.id_comp, r.retract]
  obtain ⟨j,_,u⟩ := IsLocalRing.exists_of_isUnit_sum
    (show IsUnit (∑ j, End.of (a j ≫ b j)) by rw [e]; exact isUnit_one)
  have : IsIso (a j ≫ b j) := (isUnit_iff_isIso _).mp u
  exact ⟨j,⟨retractOfComposite (a j) (b j)⟩⟩

end CatLib
