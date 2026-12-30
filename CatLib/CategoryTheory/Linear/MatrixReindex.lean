/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:11:49 +08:00
-/
module

/-
Parts of this file originally appeared in CatLib.CategoryTheory.Linear.MatrixTensor.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import Mathlib.CategoryTheory.Preadditive.Mat

/-! # Matrices supported on the graph of an index map

A row selects a single target column. A column can be empty or have
several incoming rows. Matrix composition uses no choice of an inverse
for the index map. Injectivity suffices for evaluation at one selected
column of a right factor.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace CatLib.AdditiveEnvelope
variable {C : Type*} [Category* C] [Preadditive C] {M N K : Mat_ C}

/-- A matrix supported on the graph of the index map `e`. -/
def reindexMap (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then f i ≫ eqToHom (congrArg N.X h) else 0

@[simp] theorem reindexMap_apply (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    reindexMap e f i (e i) = f i := by simp [reindexMap]

theorem reindexMap_ne (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) {i j} (h : e i ≠ j) :
    reindexMap e f i j = 0 := dite_eq_right h

@[simp] theorem reindexMap_comp_apply (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i))
    (g : N ⟶ K) (i : M.ι) (j : K.ι) : (reindexMap e f ≫ g) i j = f i ≫ g (e i) j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single (e i), reindexMap_apply]
  · intro l _ hl
    rw [reindexMap_ne _ _ hl.symm, zero_comp]
  · simp

theorem comp_reindexMap_apply_of_injective (f : M ⟶ N) (e : N.ι → K.ι)
    (he : Function.Injective e) (g : ∀ i, N.X i ⟶ K.X (e i)) (i : M.ι) (j : N.ι) :
    (f ≫ reindexMap e g) i (e j) = f i j ≫ g j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j, reindexMap_apply]
  · intro l _ hl
    rw [reindexMap_ne _ _ (fun h => hl (he h)), comp_zero]
  · simp

@[simp] theorem comp_reindexMap_apply (f : M ⟶ N) (e : N.ι ≃ K.ι)
    (g : ∀ i, N.X i ⟶ K.X (e i)) (i : M.ι) (j : N.ι) :
    (f ≫ reindexMap e g) i (e j) = f i j ≫ g j :=
  comp_reindexMap_apply_of_injective f e e.injective g i j

/-- Composition follows the two index maps, including when distinct rows merge. -/
theorem reindexMap_comp (e : M.ι → N.ι) (d : N.ι → K.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (g : ∀ i, N.X i ⟶ K.X (d i)) :
    reindexMap e f ≫ reindexMap d g = reindexMap (M := M) (N := K) (d ∘ e)
      (fun i => f i ≫ g (e i)) := by
  funext i j
  rw [reindexMap_comp_apply]
  by_cases h : d (e i) = j
  · subst j
    simp [reindexMap]
  · simp [reindexMap, h]

theorem id_eq_reindex (M : Mat_ C) : 𝟙 M = reindexMap (Equiv.refl M.ι) (fun _ => 𝟙 _) := by
  funext i j
  simp [Mat_.id_apply, reindexMap]

theorem reindexMap_congr {e d : M.ι → N.ι} {f : ∀ i, M.X i ⟶ N.X (e i)}
    {g : ∀ i, M.X i ⟶ N.X (d i)} (h : ∀ i, e i = d i)
    (w : ∀ i, f i ≫ eqToHom (congrArg N.X (h i)) = g i) : reindexMap e f = reindexMap d g := by
  obtain rfl : e = d := funext h
  exact congrArg (reindexMap e) (funext (fun i => by simpa using w i))

/-- Extensionality on a covering family of columns. -/
theorem hom_ext_of_surjective {J : Type*} (e : J → N.ι) (he : Function.Surjective e)
    {f g : M ⟶ N} (h : ∀ i j, f i (e j) = g i (e j)) : f = g := by
  ext i j
  obtain ⟨j, rfl⟩ := he j
  exact h i j

/-- The composite through a family with just one index has a single summand. -/
theorem comp_apply_of_forall_index_eq (f : M ⟶ N) (g : N ⟶ K) (i : M.ι)
    (j : N.ι) (hj : ∀ j', j' = j) (l : K.ι) : (f ≫ g) i l = f i j ≫ g j l := by
  rw [Mat_.comp_apply]
  exact Fintype.sum_eq_single j fun j' h => absurd (hj j') h

theorem entry_comp_unique [Unique N.ι] (f : M ⟶ N) (g : N ⟶ K) (i : M.ι) (j : K.ι) :
    (f ≫ g) i j = f i default ≫ g default j :=
  comp_apply_of_forall_index_eq f g i default (fun _ => Subsingleton.elim _ _) j

theorem entry_reindex_unique [Subsingleton N.ι] (e : M.ι → N.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) (j : N.ι) :
    reindexMap e f i j = f i ≫ eqToHom (congrArg N.X (Subsingleton.elim (e i) j)) := by
  simp [reindexMap, Subsingleton.elim (e i) j]

/-- Construct an isomorphism with prescribed maps and inverse entries
when both composites are identities after transporting their indices. -/
def reindexIsoOfInverse (e : M.ι → N.ι) (d : N.ι → M.ι)
    (f : ∀ i, M.X i ⟶ N.X (e i)) (g : ∀ i, N.X i ⟶ M.X (d i))
    (h : ∀ i, d (e i) = i) (h' : ∀ i, e (d i) = i)
    (l : ∀ i, (f i ≫ g (e i)) ≫ eqToHom (congrArg M.X (h i)) = 𝟙 (M.X i))
    (r : ∀ i, (g i ≫ f (d i)) ≫ eqToHom (congrArg N.X (h' i)) = 𝟙 (N.X i)) :
    M ≅ N where
  hom := reindexMap e f
  inv := reindexMap d g
  hom_inv_id := by
    rw [reindexMap_comp, id_eq_reindex]
    exact reindexMap_congr h l
  inv_hom_id := by
    rw [reindexMap_comp, id_eq_reindex]
    exact reindexMap_congr h' r

/-- Reindex by an equivalence and choose isomorphisms on each component. -/
def reindexIso (e : M.ι ≃ N.ι) (f : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N :=
  reindexIsoOfInverse e e.symm (fun i => (f i).hom)
    (fun j => eqToHom (congrArg N.X (e.apply_symm_apply j)).symm ≫ (f (e.symm j)).inv)
    e.symm_apply_apply e.apply_symm_apply
    (fun i => by simp)
    (fun j => by simp)

end CatLib.AdditiveEnvelope
