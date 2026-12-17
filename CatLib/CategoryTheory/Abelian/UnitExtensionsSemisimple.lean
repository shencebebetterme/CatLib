/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:11:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.UnitExtensions
public import CatLib.CategoryTheory.Abelian.SemisimpleLength

/-! # Semisimplicity when the unique simple has no self-extensions

By exactness in the second variable, vanishing of Ext¹ between simples
extends to vanishing of Ext¹ from a simple to every finite-length object.
Thus every step in a composition series splits. This is the abelian part
of EGNO Corollary 4.4.2.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section Vanishing

variable [HasExt.{w} C]

/-- Extend Ext¹ vanishing in the second argument from simple objects to
objects with a composition series. -/
theorem HasFiniteLength.subsingleton_ext_one {Y : C} (finite : HasFiniteLength Y)
    (X : C) (vanish : ∀ S : C, Simple S → Subsingleton (Ext.{w} X S 1)) :
    Subsingleton (Ext.{w} X Y 1) := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero z =>
    refine subsingleton_of_forall_eq 0 fun e => ?_
    rw [← Ext.comp_mk₀_id e, z.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.comp_zero]
  | snoc S ex simple _ ih =>
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have := vanish S.X₃ simple
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₂ X ex e (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Ext.zero_comp]

/-- In an abelian length category, Ext¹ vanishing between simples suffices
for semisimplicity. -/
theorem isFiniteSemisimple_of_ext_one_simples
    (vanish : ∀ S T : C, Simple S → Simple T → Subsingleton (Ext.{w} S T 1))
    (finite : ∀ X : C, HasFiniteLength X) (X : C) : IsFiniteSemisimple X := by
  refine semisimple_of_split_sequences (fun S ex simple => ?_) (finite X)
  have := (finite S.X₁).subsingleton_ext_one S.X₃ (fun T => vanish S.X₃ T simple)
  exact splitting_of_extClass_eq_zero ex (Subsingleton.elim _ _)

/-- Isomorphic end terms induce isomorphic Ext groups. -/
theorem subsingleton_ext_of_iso {S T X Y : C} (e : S ≅ X) (f : T ≅ Y) {n : ℕ}
    (vanish : Subsingleton (Ext.{w} X Y n)) : Subsingleton (Ext.{w} S T n) := by
  let i := ((extFunctor (C := C) n).mapIso e.symm.op).app T ≪≫ (extFunctorObj X n).mapIso f
  have : Subsingleton ((extFunctorObj X n).obj Y) := vanish
  exact (ConcreteCategory.bijective_of_isIso i.hom).1.subsingleton

end Vanishing

/-- EGNO 4.4.2, abelian step. Splitting self-extensions of the sole simple
implies that every object is a finite biproduct of simples. -/
theorem isFiniteSemisimple_of_unique_simple_of_split (U : C)
    (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ U))
    (split : ∀ {V : C} (i : U ⟶ V) (p : V ⟶ U) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → IsSplitEpi p)
    (finite : ∀ X : C, HasFiniteLength X) (X : C) : IsFiniteSemisimple X := by
  let := HasExt.standard C
  have vanish := subsingleton_ext_one_of_split U U split
  apply isFiniteSemisimple_of_ext_one_simples _ finite X
  intro S T hS hT
  exact subsingleton_ext_of_iso (unique S).some (unique T).some vanish

/-- The decomposition can be taken to have the fixed object U in every
summand, including the empty biproduct for the zero object. -/
theorem exists_iso_biproduct_of_unique_simple_of_split (U : C)
    (unique : ∀ (S : C) [Simple S], Nonempty (S ≅ U))
    (split : ∀ {V : C} (i : U ⟶ V) (p : V ⟶ U) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → IsSplitEpi p)
    (finite : ∀ X : C, HasFiniteLength X) (X : C) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => U) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := isFiniteSemisimple_of_unique_simple_of_split U unique split finite X
  exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun i => (unique (V i)).some)⟩⟩

end CatLib
