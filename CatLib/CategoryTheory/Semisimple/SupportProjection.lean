/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:20:22 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.TensorSewing

/-! # Projections for a finite semisimple object

Maps out of a semisimple object are determined on the supporting simple
objects. This gives canonical isotypic projections even when the ambient
category is not semisimple or the simples are not split.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple.Supports
open CategoryTheory Limits Category MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {I J : Type*}
  {B D : C} {V : I → C} {W : J → C} [∀ i, Simple (V i)] [∀ j, Simple (W j)]
  (s : Supports V B) (t : Supports W D)

include s in
/-- A resolution of the identity through the given simple labels. -/
theorem resolution : ∃ (n : ℕ) (v : Fin n → I) (r : ∀ a, B ⟶ V (v a))
    (m : ∀ a, V (v a) ⟶ B), ∑ a, r a ≫ m a = 𝟙 B := by
  obtain ⟨n, v, ⟨e⟩⟩ := s.decomposition
  let L (a : Fin n) := V (v a)
  let r (l : Fin n) := e.hom ≫ biproduct.π L l
  let m (l : Fin n) := biproduct.ι L l ≫ e.inv
  have total : ∑ l, r l ≫ m l = 𝟙 B := by
    simp only [r, m, assoc, ← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π L _), ← Preadditive.sum_comp, biproduct.total,
      id_comp, Iso.hom_inv_id]
  exact ⟨n, v, r, m, total⟩

include s in
/-- The images of inclusions from simple objects detect arrows out of
the image of a semisimple object under any additive functor. -/
theorem map_ext {E : Type*} [Category* E] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : E} {f g : F.obj B ⟶ X}
    (h : ∀ i (a : V i ⟶ B), F.map a ≫ f = F.map a ≫ g) : f = g := by
  obtain ⟨n, v, r, m, total⟩ := s.resolution
  rw [← id_comp f, ← id_comp g, ← F.map_id, ← total, F.map_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  simp only [Functor.map_comp, assoc, h]

include s in
theorem ext {X : C} {f g : B ⟶ X} (h : ∀ i (a : V i ⟶ B), a ≫ f = a ≫ g) :
    f = g :=
  s.map_ext (𝟭 C) h

include s in
theorem exists_projection (i : I) :
    ∃ p : B ⟶ B, ∀ j (a : V j ⟶ B), a ≫ p = if j = i then a else 0 := by
  obtain ⟨n, v, r, m, total⟩ := s.resolution
  refine ⟨∑ l, if v l = i then r l ≫ m l else 0, fun j a => ?_⟩
  have off (l : Fin n) (hne : v l ≠ j) : a ≫ r l = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hne (s.separated _ _ (asIso (a ≫ r l)).symm)
  rw [Preadditive.comp_sum]
  split_ifs with h
  · subst i
    conv => rhs; rw [← comp_id a, ← total, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · rw [comp_zero, ← assoc, off l hl, zero_comp]
  · refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · rw [← assoc, off l (hl ▸ Ne.symm h), zero_comp]
    · exact comp_zero

/-- Projection onto the summands isomorphic to `V i`. -/
def projection (i : I) : B ⟶ B := Classical.choose (s.exists_projection i)

/-- The defining equations characterize the projection on every copy
of every supporting simple. -/
theorem comp_projection (i j : I) (f : V j ⟶ B) :
    f ≫ s.projection i = if j = i then f else 0 :=
  Classical.choose_spec (s.exists_projection i) j f

include s in
theorem sum_projection [Fintype I] : ∑ i, s.projection i = 𝟙 B := by
  apply s.ext
  intro i a
  simp [Preadditive.comp_sum, comp_projection]

variable [MonoidalCategory C] [MonoidalPreadditive C]

include s t in
/-- To compare arrows from the tensor product it suffices to precompose
with each tensor product of two multiplicity vectors. -/
theorem tensor_ext {X : C} {f g : B ⊗ D ⟶ X}
    (h : ∀ i j (a : V i ⟶ B) (b : W j ⟶ D), (a ⊗ₘ b) ≫ f = (a ⊗ₘ b) ≫ g) : f = g := by
  apply s.map_ext (tensorRight D)
  intro i a
  apply t.map_ext (tensorLeft (V i))
  intro j b
  simpa only [tensorHom_def', assoc] using! h i j a b

/-- The projector associated to a set of pairs of labels. -/
def pairProjection [Fintype I] [Fintype J] (P : I × J → Prop) : B ⊗ D ⟶ B ⊗ D :=
  ∑ a : I × J, if P a then s.projection a.1 ⊗ₘ t.projection a.2 else 0

theorem comp_pairProjection [Fintype I] [Fintype J] (P : I × J → Prop)
    (i : I) (j : J) (a : V i ⟶ B) (b : W j ⟶ D) :
    (a ⊗ₘ b) ≫ s.pairProjection t P = if P (i,j) then a ⊗ₘ b else 0 := by
  rw [pairProjection, Preadditive.comp_sum, Finset.sum_eq_single (i,j)]
  · simp only [comp_ite, comp_zero, tensorHom_comp_tensorHom, comp_projection, ite_true]
  · rintro ⟨m,n⟩ _ h
    simp only [comp_ite, tensorHom_comp_tensorHom, comp_projection, comp_zero]
    by_cases e : i = m
    · have ne : j ≠ n := fun q => h (Prod.ext e.symm q.symm)
      simp [ne, tensorHom_def]
    · simp [e, tensorHom_def]
  · simp

end CatLib.Semisimple.Supports
