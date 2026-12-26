/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monomial morphisms of the additive envelope of a preadditive category.
-/
public import Mathlib.CategoryTheory.Preadditive.Mat

@[expose] public section
/-! # Monomial morphisms of the additive envelope -/

open CategoryTheory

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

open Classical in
/-- The monomial morphism of a map `e` of index sets and a family of morphisms
`φ i : M.X i ⟶ N.X (e i)`: the matrix whose entry at `(i, j)` is `φ i` when `e i = j` and zero
otherwise. -/
noncomputable def mono {M N : Mat_ C} (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then φ i ≫ eqToHom (congrArg N.X h) else 0

section

variable {M N K : Mat_ C}

/-- The entry of a monomial morphism in the column chosen by the index map. -/
@[simp]
theorem mono_apply_self (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    mono e φ i (e i) = φ i := by
  simp [mono]

/-- The entries of a monomial morphism off the graph of the index map vanish. -/
theorem mono_apply_of_ne (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) {i : M.ι} {j : N.ι}
    (h : e i ≠ j) : mono e φ i j = 0 := by
  simp [mono, h]

/-- A monomial morphism followed by a matrix: the row `i` of the composite is the row `e i` of
the matrix composed with `φ i`. -/
@[simp]
theorem mono_comp_apply (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (G : N ⟶ K) (i : M.ι)
    (k : K.ι) : (mono e φ ≫ G) i k = φ i ≫ G (e i) k := by
  rw [comp_apply, Finset.sum_eq_single (e i)]
  · rw [mono_apply_self]
  · intro j _ hj
    rw [mono_apply_of_ne e φ (Ne.symm hj), Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix followed by a monomial morphism with injective index map: the column `e j` of the
composite is the column `j` of the matrix composed with `φ j`. -/
theorem comp_mono_apply (F : K ⟶ M) (e : M.ι → N.ι) (he : Function.Injective e)
    (φ : ∀ i, M.X i ⟶ N.X (e i)) (k : K.ι) (j : M.ι) :
    (F ≫ mono e φ) k (e j) = F k j ≫ φ j := by
  rw [comp_apply, Finset.sum_eq_single j]
  · rw [mono_apply_self]
  · intro i _ hi
    rw [mono_apply_of_ne e φ (fun h => hi (he h)), Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Two monomial morphisms are equal when their index maps agree and their components agree
along the identification of the targets. -/
theorem mono_congr {e e' : M.ι → N.ι} {φ : ∀ i, M.X i ⟶ N.X (e i)}
    {φ' : ∀ i, M.X i ⟶ N.X (e' i)}
    (h : ∀ i, ∃ hi : e i = e' i, φ i ≫ eqToHom (congrArg N.X hi) = φ' i) :
    mono e φ = mono e' φ' := by
  obtain rfl : e = e' := funext fun i => (h i).1
  have hφ : φ = φ' := funext fun i => by
    obtain ⟨_, hi⟩ := h i
    simpa using hi
  rw [hφ]

/-- The identity is the monomial morphism of the identity map and the identity morphisms. -/
theorem id_eq_mono (M : Mat_ C) : 𝟙 M = mono (M := M) (N := M) id fun i => 𝟙 (M.X i) := by
  classical
  ext i j
  by_cases h : i = j
  · subst h
    rw [id_apply_self]
    exact (mono_apply_self (M := M) (N := M) id (fun i => 𝟙 (M.X i)) i).symm
  · rw [id_apply_of_ne _ _ _ h, mono_apply_of_ne _ _ h]

/-- The composite of two monomial morphisms is the monomial morphism of the composite index map
and the composite components. -/
theorem mono_comp_mono (e : M.ι → N.ι) (φ : ∀ i, M.X i ⟶ N.X (e i)) (e' : N.ι → K.ι)
    (φ' : ∀ j, N.X j ⟶ K.X (e' j)) :
    mono e φ ≫ mono e' φ' = mono (M := M) (N := K) (e' ∘ e) fun i => φ i ≫ φ' (e i) := by
  ext i k
  rw [mono_comp_apply]
  by_cases h : e' (e i) = k
  · subst h
    rw [mono_apply_self]
    exact (mono_apply_self (M := M) (N := K) (e' ∘ e) (fun i => φ i ≫ φ' (e i)) i).symm
  · rw [mono_apply_of_ne _ _ h, Limits.comp_zero]
    exact (mono_apply_of_ne (M := M) (N := K) (e' ∘ e) _ h).symm

/-- Two matrices are equal when their entries agree in all columns of the form `e j`, for a
surjective map `e` onto the index set of the target. -/
theorem hom_ext_of_surjective {J : Type*} (e : J → N.ι) (he : Function.Surjective e)
    {f g : M ⟶ N} (h : ∀ i j, f i (e j) = g i (e j)) : f = g := by
  ext i j
  obtain ⟨j, rfl⟩ := he j
  exact h i j

/-- The isomorphism formed by two monomial morphisms whose index maps are inverse to each other
and whose components are inverse to each other, along the identifications of the indices. -/
noncomputable def monoIso (e : M.ι → N.ι) (e' : N.ι → M.ι) (φ : ∀ i, M.X i ⟶ N.X (e i))
    (ψ : ∀ j, N.X j ⟶ M.X (e' j))
    (h₁ : ∀ i, ∃ hi : e' (e i) = i, (φ i ≫ ψ (e i)) ≫ eqToHom (congrArg M.X hi) = 𝟙 (M.X i))
    (h₂ : ∀ j, ∃ hj : e (e' j) = j, (ψ j ≫ φ (e' j)) ≫ eqToHom (congrArg N.X hj) = 𝟙 (N.X j)) :
    M ≅ N where
  hom := mono e φ
  inv := mono e' ψ
  hom_inv_id := by
    rw [mono_comp_mono, id_eq_mono]
    exact mono_congr h₁
  inv_hom_id := by
    rw [mono_comp_mono, id_eq_mono]
    exact mono_congr h₂

/-! ### Comonomial morphisms -/

end

end CategoryTheory.Mat_
