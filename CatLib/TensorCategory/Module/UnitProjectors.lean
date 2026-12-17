/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:53:21 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.UnitDecomposition
public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-! # Splitting a function algebra of endomorphisms of the unit

A choice of coordinates on the endomorphisms of the unit determines
the simple summands and the projections onto them. This gives a labelled
version of the unit decomposition in EGNO 4.3.8 for use in 7.12.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.MultiringCategory
open CategoryTheory MonoidalCategory Limits Idempotents
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C]
    {ι : Type*} [DecidableEq ι] (e : End (𝟙_ C) ≃ₐ[k] (ι → k))

local notation "U" => 𝟙_ C

/-- The coordinate idempotents in the given algebra presentation. -/
def coordinate (j : ι) : End U := e.symm (Pi.single j 1)

@[simp] theorem eval_coordinate (j : ι) : e (coordinate e j) = Pi.single j 1 :=
  e.apply_symm_apply _

theorem coordinate_sq (j : ι) : coordinate e j * coordinate e j = coordinate e j := by
  apply e.injective
  ext l
  by_cases h : l = j <;> simp [h]

theorem coordinate_mul (j l : ι) (ne : j ≠ l) : coordinate e j * coordinate e l = 0 := by
  apply e.injective
  ext r
  by_cases h : r = j
  · subst r
    simp [ne]
  · simp [Pi.single_apply, h]

theorem coordinate_sum [Fintype ι] : ∑ j, coordinate e j = 1 := by
  apply e.injective
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- Any nonzero idempotent supported at just one coordinate is that coordinate. -/
theorem coordinate_unique (j : ι) (a : End U) (ha : a ≠ 0) (hs : a * a = a)
    (hj : coordinate e j * a = a) : a = coordinate e j := by
  have supp (l : ι) (hl : l ≠ j) : e a l = 0 := by
    simpa [Pi.single_apply, hl] using (congrFun (congrArg e hj) l).symm
  have nz : e a j ≠ 0 := by
    intro hz
    apply ha
    apply e.injective
    ext l
    by_cases h : l = j
    · simp [h, hz]
    · simp [supp l h]
  apply e.injective
  ext l
  by_cases h : l = j
  · subst l
    have eq : e a j * e a j = e a j := by simpa using congrFun (congrArg e hs) j
    simpa using (mul_left_cancel₀ nz (eq.trans (mul_one _).symm))
  · simp [supp l h, h]

variable [MonoidalPreadditive C] [MultiringCategory k C] [RightRigidCategory C]

/-- A simple subobject of a coordinate summand splits off the entire unit.
The resulting nonzero subprojection is already the given coordinate. -/
theorem simple_coordinate (j : ι) {X : C} (i : X ⟶ U) (p : U ⟶ X)
    (hi : i ≫ p = 𝟙 X) (hp : p ≫ i = (coordinate e j).asHom) : Simple X := by
  have nz : ¬ IsZero X := by
    intro z
    have hzero : coordinate e j = 0 := End.ext (hp.symm.trans (by rw [z.eq_zero_of_tgt p, zero_comp]; rfl))
    simpa using congrFun (congrArg e hzero) j
  let : Mono i := mono_of_mono_fac hi
  obtain ⟨A, sa, m, mm⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono nz
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := isSplitMono_simple_unit_subobject k (m ≫ i)
  have h : m ≫ i ≫ t = 𝟙 A := (Category.assoc _ _ _).symm.trans ht
  have eq : End.of (t ≫ m ≫ i) = coordinate e j := by
    apply coordinate_unique
    · intro hz
      have z : t ≫ m ≫ i = 0 := congrArg End.asHom hz
      apply id_nonzero A
      calc
        _ = m ≫ i ≫ (t ≫ m ≫ i) ≫ t := by simp only [Category.assoc, h, Category.comp_id]
        _ = 0 := by rw [z, zero_comp, comp_zero, comp_zero]
    · apply End.ext
      change (t ≫ m ≫ i) ≫ t ≫ m ≫ i = t ≫ m ≫ i
      rw [Category.assoc, ← Category.assoc (m ≫ i), ht, Category.id_comp]
    · apply End.ext
      change (t ≫ m ≫ i) ≫ (coordinate e j).asHom = t ≫ m ≫ i
      rw [← hp, Category.assoc, Category.assoc, ← Category.assoc i, hi, Category.id_comp]
  have he : t ≫ m ≫ i = p ≫ i := (congrArg End.asHom eq).trans hp.symm
  exact Simple.of_iso (Y := A) ⟨i ≫ t, m,
    by rw [Category.assoc, (cancel_mono i).mp ((Category.assoc _ _ _).trans he), hi], h⟩

/-- The isomorphism is specified together with all of its matrix coefficients. -/
theorem exists_simple_projectors [Fintype ι] :
    ∃ (V : ι → C) (a : U ≅ ⨁ V), (∀ j, Simple (V j)) ∧
      ∀ j, a.hom ≫ biproduct.π V j ≫ biproduct.ι V j ≫ a.inv = (coordinate e j).asHom := by
  choose V i p hi hp using fun j =>
    IsIdempotentComplete.idempotents_split U (coordinate e j).asHom
      (congrArg End.asHom (coordinate_sq e j))
  have orth (j l : ι) (ne : j ≠ l) : i j ≫ p l = 0 := by
    have h : (p j ≫ i j) ≫ p l ≫ i l = 0 := by
      rw [hp, hp]
      exact congrArg End.asHom (coordinate_mul e l j ne.symm)
    simpa [hi, Category.assoc, ← Category.assoc (i j) (p j), ← Category.assoc (i l) (p l)]
      using congrArg (fun f => i j ≫ f ≫ p l) h
  let a : U ≅ ⨁ V := {
    hom := biproduct.lift p
    inv := biproduct.desc i
    hom_inv_id := by
      rw [biproduct.lift_desc]
      simp only [hp, ← End.sum_asHom, coordinate_sum, End.one_asHom]
    inv_hom_id := by
      apply biproduct.hom_ext
      intro l
      apply biproduct.hom_ext'
      intro j
      by_cases h : j = l
      · subst j
        simp [hi]
      · simp [orth j l h, biproduct.ι_π_ne _ h] }
  refine ⟨V, a, fun j => simple_coordinate e j (i j) (p j) (hi j) (hp j), fun j => ?_⟩
  simp [a, hp]

end CatLib.MultiringCategory
