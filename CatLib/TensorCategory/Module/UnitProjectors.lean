/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:53:21 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.UnitDecomposition
public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-! # Splitting a function algebra of endomorphisms of the unit

An embedded function algebra containing every idempotent determines
the simple summands and their projections. The other endomorphisms
need not belong to this algebra. This gives a labelled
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

section Embedding
variable (f : (ι → k) →ₐ[k] End (𝟙_ C))

private theorem single_sq (j : ι) : f (Pi.single j 1) * f (Pi.single j 1) = f (Pi.single j 1) := by
  rw [← map_mul]
  congr 1
  ext l
  by_cases h : l = j <;> simp [h]

private theorem single_mul (j l : ι) (ne : j ≠ l) :
    f (Pi.single j 1) * f (Pi.single l 1) = 0 := by
  rw [← map_mul, ← map_zero f]
  congr 1
  ext r
  by_cases h : r = j
  · subst r
    simp [ne]
  · simp [Pi.single_apply, h]

private theorem single_sum [Fintype ι] : ∑ j, f (Pi.single j 1) = 1 := by
  rw [← map_sum, ← map_one f]
  congr 1
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

variable (inj : Function.Injective f) (lift : ∀ a : End (𝟙_ C), a * a = a → a ∈ Set.range f)
include inj lift

/-- A nonzero idempotent below a coordinate is the entire coordinate.
It suffices for the function algebra to contain every idempotent. -/
theorem coordinate_unique_of_range (j : ι) (a : End U) (ha : a ≠ 0) (hs : a * a = a)
    (hj : f (Pi.single j 1) * a = a) : a = f (Pi.single j 1) := by
  obtain ⟨r, rfl⟩ := lift a hs
  rw [← map_mul] at hj hs
  have supp (l : ι) (hl : l ≠ j) : r l = 0 := by
    simpa [Pi.single_apply, hl] using (congrFun (inj hj) l).symm
  have nz : r j ≠ 0 := by
    intro hz
    have hzero : r = 0 := by
      ext l
      by_cases h : l = j
      · simp [h, hz]
      · exact supp l h
    exact ha (by rw [hzero, map_zero])
  apply congrArg f
  ext l
  by_cases h : l = j
  · subst l
    have eq : r j * r j = r j := congrFun (inj hs) j
    simpa using (mul_left_cancel₀ nz (eq.trans (mul_one _).symm))
  · simp [supp l h, h]

variable [MonoidalPreadditive C] [MultiringCategory k C] [RightRigidCategory C]

/-- A simple subobject of a coordinate summand splits off the entire unit.
The resulting nonzero subprojection is already the given coordinate. -/
theorem simple_coordinate_of_range (j : ι) {X : C} (i : X ⟶ U) (p : U ⟶ X)
    (hi : i ≫ p = 𝟙 X) (hp : p ≫ i = (f (Pi.single j 1)).asHom) : Simple X := by
  have nz : ¬ IsZero X := by
    intro z
    have hzero : f (Pi.single j 1) = f 0 := by
      rw [map_zero]
      exact End.ext (hp.symm.trans (by rw [z.eq_zero_of_tgt p, zero_comp]; rfl))
    simpa using congrFun (inj hzero) j
  let : Mono i := mono_of_mono_fac hi
  obtain ⟨A, sa, m, mm⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono nz
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := isSplitMono_simple_unit_subobject k (m ≫ i)
  have h : m ≫ i ≫ t = 𝟙 A := (Category.assoc _ _ _).symm.trans ht
  have eq : End.of (t ≫ m ≫ i) = f (Pi.single j 1) := by
    apply coordinate_unique_of_range f inj lift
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
      change (t ≫ m ≫ i) ≫ (f (Pi.single j 1)).asHom = t ≫ m ≫ i
      rw [← hp, Category.assoc, Category.assoc, ← Category.assoc i, hi, Category.id_comp]
  have he : t ≫ m ≫ i = p ≫ i := (congrArg End.asHom eq).trans hp.symm
  exact Simple.of_iso (Y := A) ⟨i ≫ t, m,
    by rw [Category.assoc, (cancel_mono i).mp ((Category.assoc _ _ _).trans he), hi], h⟩

/-- All simple unit summands are cut out by the coordinate idempotents of
any embedded function algebra containing all idempotents. -/
theorem exists_simple_projectors_of_range [Fintype ι] :
    ∃ (V : ι → C) (a : U ≅ ⨁ V), (∀ j, Simple (V j)) ∧
      ∀ j, a.hom ≫ biproduct.π V j ≫ biproduct.ι V j ≫ a.inv = (f (Pi.single j 1)).asHom := by
  choose V i p hi hp using fun j =>
    IsIdempotentComplete.idempotents_split U (f (Pi.single j 1)).asHom
      (congrArg End.asHom (single_sq f j))
  have orth (j l : ι) (ne : j ≠ l) : i j ≫ p l = 0 := by
    have h : (p j ≫ i j) ≫ p l ≫ i l = 0 := by
      rw [hp, hp]
      exact congrArg End.asHom (single_mul f l j ne.symm)
    simpa [hi, Category.assoc, ← Category.assoc (i j) (p j), ← Category.assoc (i l) (p l)]
      using congrArg (fun f => i j ≫ f ≫ p l) h
  let a : U ≅ ⨁ V := {
    hom := biproduct.lift p
    inv := biproduct.desc i
    hom_inv_id := by
      rw [biproduct.lift_desc]
      simp only [hp, ← End.sum_asHom, single_sum f, End.one_asHom]
    inv_hom_id := by
      apply biproduct.hom_ext
      intro l
      apply biproduct.hom_ext'
      intro j
      by_cases h : j = l
      · subst j
        simp [hi]
      · simp [orth j l h, biproduct.ι_π_ne _ h] }
  refine ⟨V, a, fun j => simple_coordinate_of_range f inj lift j (i j) (p j) (hi j) (hp j), fun j => ?_⟩
  simp [a, hp]

/-- The tensor unit is simple exactly when there is a single coordinate.
No finiteness assumption on the index type is needed. -/
theorem simple_unit_iff_single_coordinate :
    Simple U ↔ Nonempty ι ∧ Subsingleton ι := by
  constructor
  · intro h
    constructor
    · by_contra! empty
      have e : (1 : ι → k) = 0 := by ext j; exact isEmptyElim j
      have eq : f 1 = f 0 := congrArg f e
      rw [map_one, map_zero] at eq
      exact id_nonzero U (congrArg End.asHom eq)
    · constructor
      intro i j
      by_contra ne
      let a := f (Pi.single i 1)
      have ha : a.asHom ≠ 0 := by
        intro z
        have eq : f (Pi.single i 1) = f 0 := by rw [map_zero]; exact End.ext z
        simpa using congrFun (inj eq) i
      have := isIso_of_hom_simple ha
      have eq : a.asHom ≫ a.asHom = a.asHom := congrArg End.asHom (single_sq f i)
      have e : f (Pi.single i 1) = f 1 := by
        rw [map_one]
        exact End.ext ((cancel_epi a.asHom).mp (eq.trans (Category.comp_id _).symm))
      simpa [Ne.symm ne] using congrFun (inj e) j
  · rintro ⟨⟨i⟩, hi⟩
    have e : Pi.single i (1 : k) = (1 : ι → k) := by
      ext j
      rw [hi.elim j i]
      simp
    exact simple_coordinate_of_range f inj lift i (𝟙 U) (𝟙 U) (Category.id_comp _)
      (by rw [e, map_one, End.one_asHom, Category.id_comp])

end Embedding

theorem coordinate_sq (j : ι) : coordinate e j * coordinate e j = coordinate e j :=
  single_sq e.symm.toAlgHom j

theorem coordinate_mul (j l : ι) (ne : j ≠ l) : coordinate e j * coordinate e l = 0 :=
  single_mul e.symm.toAlgHom j l ne

theorem coordinate_sum [Fintype ι] : ∑ j, coordinate e j = 1 :=
  single_sum e.symm.toAlgHom

/-- Any nonzero idempotent supported at just one coordinate is that coordinate. -/
theorem coordinate_unique (j : ι) (a : End U) (ha : a ≠ 0) (hs : a * a = a)
    (hj : coordinate e j * a = a) : a = coordinate e j :=
  coordinate_unique_of_range e.symm.toAlgHom e.symm.injective
    (fun b _ => e.symm.surjective b) j a ha hs hj

variable [MonoidalPreadditive C] [MultiringCategory k C] [RightRigidCategory C]

/-- A summand corresponding to a single coordinate is simple. -/
theorem simple_coordinate (j : ι) {X : C} (i : X ⟶ U) (p : U ⟶ X)
    (hi : i ≫ p = 𝟙 X) (hp : p ≫ i = (coordinate e j).asHom) : Simple X :=
  simple_coordinate_of_range e.symm.toAlgHom e.symm.injective
    (fun b _ => e.symm.surjective b) j i p hi hp

/-- The isomorphism is specified together with all of its matrix coefficients. -/
theorem exists_simple_projectors [Fintype ι] :
    ∃ (V : ι → C) (a : U ≅ ⨁ V), (∀ j, Simple (V j)) ∧
      ∀ j, a.hom ≫ biproduct.π V j ≫ biproduct.ι V j ≫ a.inv = (coordinate e j).asHom :=
  exists_simple_projectors_of_range e.symm.toAlgHom e.symm.injective
    (fun b _ => e.symm.surjective b)

end CatLib.MultiringCategory
