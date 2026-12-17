/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:44:12 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Extending a perfect Hom pairing from a generator

An endomorphism-invariant pairing on Q extends uniquely to all retracts
of finite sums of Q. For a decomposition 1_P = ∑ iⱼ pⱼ the extended form
pairs g : P ⟶ V with x : U ⟶ P by summing the pairings of pⱼ ≫ g with
x ≫ iⱼ. No finite-dimensionality of the Hom spaces is required.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.GeneratorPairing

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {U V Q P R : C}
set_option backward.isDefEq.respectTransparency false

/-- The adjointness condition for the two actions of End(Q). -/
abbrev Balanced (β : (Q ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ Q)) : Prop :=
  ∀ (t : Q ⟶ Q) (g : Q ⟶ V) (x : U ⟶ Q), β (t ≫ g) x = β g (x ≫ t)

variable (β : (Q ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ Q))
  {ι : Type*} [Fintype ι] (i : ι → (P ⟶ Q)) (p : ι → (Q ⟶ P))

/-- The sum of the forms on the summands, restricted to P. -/
def form : (P ⟶ V) →ₗ[k] Module.Dual k (U ⟶ P) :=
  ∑ j, (Linear.rightComp k U (i j)).dualMap ∘ₗ β.toLinearMap ∘ₗ Linear.leftComp k V (p j)

theorem form_apply (g : P ⟶ V) (x : U ⟶ P) :
    form β i p g x = ∑ j, β (p j ≫ g) (x ≫ i j) := by
  simp [form, LinearMap.sum_apply]

variable (h : Balanced β) (idP : ∑ j, i j ≫ p j = 𝟙 P)
include h idP

/-- Naturality when the intervening map lands in the generator. -/
theorem form_to_generator (f : P ⟶ Q) (g : Q ⟶ V) (x : U ⟶ P) :
    form β i p (f ≫ g) x = β g (x ≫ f) := by
  rw [form_apply]
  calc
    _ = ∑ j, β g ((x ≫ i j) ≫ p j ≫ f) := Finset.sum_congr rfl fun j _ => by
      rw [← Category.assoc (p j), h]
    _ = β g (x ≫ (∑ j, i j ≫ p j) ≫ f) := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Category.assoc]
    _ = _ := by rw [idP, Category.id_comp]

/-- Naturality when the intervening map starts in the generator. -/
theorem form_from_generator (f : Q ⟶ P) (g : P ⟶ V) (x : U ⟶ Q) :
    form β i p g (x ≫ f) = β (f ≫ g) x := by
  rw [form_apply]
  calc
    _ = ∑ j, β ((f ≫ i j) ≫ p j ≫ g) x := Finset.sum_congr rfl fun j _ => by
      rw [h, Category.assoc]
    _ = β (f ≫ (∑ j, i j ≫ p j) ≫ g) x := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, LinearMap.sum_apply,
        Category.assoc]
    _ = _ := by rw [idP, Category.id_comp]

/-- The form on a retract is a linear equivalence, over any commutative
semiring. The inverse takes a covector, restricts it along each projection
from Q, and applies the inverse of the original pairing. -/
def equiv : (P ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ P) := by
  let t := form β i p
  refine LinearEquiv.ofBijective t ⟨?_, ?_⟩
  · intro f g eq
    have entry (j : ι) : p j ≫ f = p j ≫ g := by
      apply β.injective
      ext x
      rw [← form_from_generator β i p h idP, ← form_from_generator β i p h idP]
      exact DFunLike.congr_fun eq _
    calc
      f = (∑ j, i j ≫ p j) ≫ f := by rw [idP, Category.id_comp]
      _ = (∑ j, i j ≫ p j) ≫ g := by
        simp only [Preadditive.sum_comp, Category.assoc, entry]
      _ = g := by rw [idP, Category.id_comp]
  · intro ℓ
    let part (j : ι) := β.symm (ℓ ∘ₗ Linear.rightComp k U (p j))
    refine ⟨∑ j, i j ≫ part j, ?_⟩
    ext x
    change form β i p (∑ j, i j ≫ part j) x = ℓ x
    rw [map_sum, LinearMap.sum_apply]
    simp only [form_to_generator β i p h idP, part, β.apply_symm_apply,
      LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc]
    rw [← map_sum, ← Preadditive.comp_sum, idP, Category.comp_id]

@[simp] theorem equiv_apply (g : P ⟶ V) (x : U ⟶ P) :
    equiv β i p h idP g x = form β i p g x := rfl

variable {κ : Type*} [Fintype κ] (i' : κ → (R ⟶ Q)) (p' : κ → (Q ⟶ R))
  (idR : ∑ j, i' j ≫ p' j = 𝟙 R)

/-- Naturality for arbitrary maps between two finite-sum retracts. The
two decompositions may have different index types and cardinalities. -/
theorem equiv_natural (f : P ⟶ R) (g : R ⟶ V) (x : U ⟶ P) :
    equiv β i p h idP (f ≫ g) x = equiv β i' p' h idR g (x ≫ f) := by
  rw [equiv_apply, equiv_apply, form_apply β i' p']
  calc
    _ = form β i p (∑ j, (f ≫ i' j) ≫ p' j ≫ g) x := by
      congr 2
      calc
        f ≫ g = f ≫ (∑ j, i' j ≫ p' j) ≫ g := by rw [idR, Category.id_comp]
        _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [form_to_generator β i p h idP (f ≫ i' j), Category.assoc]

/-- The same form is obtained from every decomposition of the identity. -/
theorem equiv_independent {j : κ → (P ⟶ Q)} {q : κ → (Q ⟶ P)}
    (eqP : ∑ l, j l ≫ q l = 𝟙 P) : equiv β i p h idP = equiv β j q h eqP := by
  ext g x
  simpa using equiv_natural β i p h idP j q eqP (𝟙 P) g x

omit h idP

/-- Every projective is a retract of a finite sum of copies of Q, expressed
without assuming chosen biproducts in C. -/
abbrev GeneratesProjectives (Q : C) : Prop :=
  ∀ P : C, [Projective P] → ∃ (n : ℕ) (i : Fin n → (P ⟶ Q)) (p : Fin n → (Q ⟶ P)),
    ∑ j, i j ≫ p j = 𝟙 P

/-- Extend the pairing to each projective using any decomposition. -/
def extend (h : Balanced β) (gen : GeneratesProjectives Q) (P : C) [Projective P] :
    (P ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ P) :=
  equiv β (gen P).choose_spec.choose (gen P).choose_spec.choose_spec.choose h
    (gen P).choose_spec.choose_spec.choose_spec

theorem extend_natural (h : Balanced β) (gen : GeneratesProjectives Q) [Projective P]
    [Projective R] (f : P ⟶ R) (g : R ⟶ V) (x : U ⟶ P) :
    extend β h gen P (f ≫ g) x = extend β h gen R g (x ≫ f) :=
  equiv_natural β _ _ h _ _ _ _ f g x

/-- The extension on the generator is the original pairing whenever the
generator belongs to the family of projectives. -/
theorem extend_generator (h : Balanced β) (gen : GeneratesProjectives Q) [Projective Q] :
    extend β h gen Q = β := by
  ext g x
  change form β (gen Q).choose_spec.choose (gen Q).choose_spec.choose_spec.choose g x = _
  simpa only [Category.id_comp, Category.comp_id] using
    form_to_generator β (gen Q).choose_spec.choose (gen Q).choose_spec.choose_spec.choose h
      (gen Q).choose_spec.choose_spec.choose_spec (𝟙 Q) g x

/-- Evaluation on any natural family agreeing with β on Q is forced by
the finite decomposition of every projective identity. -/
theorem extend_unique (h : Balanced β) (gen : GeneratesProjectives Q) [Projective Q]
    (t : ∀ (P : C) [Projective P], (P ⟶ V) ≃ₗ[k] Module.Dual k (U ⟶ P))
    (tn : ∀ {P R : C} [Projective P] [Projective R] (f : P ⟶ R) (g : R ⟶ V) (x : U ⟶ P),
      t P (f ≫ g) x = t R g (x ≫ f))
    (atQ : t Q = β) (P : C) [Projective P] : t P = extend β h gen P := by
  let i := (gen P).choose_spec.choose
  let p := (gen P).choose_spec.choose_spec.choose
  have idP : ∑ j, i j ≫ p j = 𝟙 P := (gen P).choose_spec.choose_spec.choose_spec
  ext g x
  change t P g x = form β i p g x
  rw [form_apply]
  calc
    _ = t P ((∑ j, i j ≫ p j) ≫ g) x := by rw [idP, Category.id_comp]
    _ = _ := by
      simp only [Preadditive.sum_comp, map_sum, LinearMap.sum_apply, Category.assoc]
      exact Finset.sum_congr rfl fun j _ => (tn (i j) (p j ≫ g) x).trans (by rw [atQ])

end CatLib.GeneratorPairing
