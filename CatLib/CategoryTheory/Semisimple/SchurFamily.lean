/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Completeness
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Tactic.Abel

@[expose] public section
/-! # Direct summands of finite direct sums of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Idempotent

variable {I : Type w} {X : I → C}

/-- In an orthonormal system `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)`, each `a t` is fixed
by the sum of the idempotents `b t ≫ a t`. -/
theorem comp_sum_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (t : T) : a t ≫ ∑ t', b t' ≫ a t' = a t := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [← Category.assoc, hab, Category.id_comp]
  · intro t' _ ht'
    rw [← Category.assoc, hab' t t' (Ne.symm ht'), zero_comp]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- In an orthonormal system `a t : X (idx t) ⟶ Z`, `b t : Z ⟶ X (idx t)`, each `b t` is fixed
by the sum of the idempotents `b t ≫ a t`. -/
theorem sum_comp_of_orthonormal {Z : C} {T : Type*} [Fintype T] (idx : T → I)
    (a : ∀ t, X (idx t) ⟶ Z) (b : ∀ t, Z ⟶ X (idx t)) (hab : ∀ t, a t ≫ b t = 𝟙 (X (idx t)))
    (hab' : ∀ t t', t ≠ t' → a t ≫ b t' = 0) (t : T) : (∑ t', b t' ≫ a t') ≫ b t = b t := by
  classical
  rw [Preadditive.sum_comp, Finset.sum_eq_single t]
  · rw [Category.assoc, hab, Category.comp_id]
  · intro t' _ ht'
    rw [Category.assoc, hab' t' t ht', comp_zero]
  · intro h; exact absurd (Finset.mem_univ t) h

end Idempotent

variable {I : Type w} {X : I → C}

/-- A member of a Hom-orthogonal family with scalar endomorphisms and nonzero identity is a
simple object, provided that every object is a finite direct sum of members of the family. -/
theorem simple_of_forall_decomposition (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hdec : ∀ Y : C, Nonempty (Decomposition X Y)) (i : I) (hX : 𝟙 (X i) ≠ 0) :
    Simple (X i) := by
  classical
  refine ⟨fun {Y} g _ => ⟨fun hiso hg => ?_, fun hg => ?_⟩⟩
  · apply hX
    subst hg
    rw [← IsIso.inv_hom_id (0 : Y ⟶ X i), comp_zero]
  · obtain ⟨D⟩ := hdec Y
    have hex : ∃ j, D.ι j ≫ g ≠ 0 := by
      by_contra hcon
      apply hg
      rw [← D.total_comp g]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [not_exists_not.mp hcon j, comp_zero]
    obtain ⟨j, hj⟩ := hex
    have hji : D.idx j = i := by
      by_contra hne
      exact hj (o.eq_zero hne _)
    obtain ⟨c, hc⟩ := hs i (D.incl i ⟨j, hji⟩ ≫ g)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hj
      rw [zero_smul] at hc
      have : D.ι j = eqToHom (congrArg X hji) ≫ D.incl i ⟨j, hji⟩ := by
        simp [Decomposition.incl]
      rw [this, Category.assoc, hc, comp_zero]
    have h1 : (c⁻¹ • D.incl i ⟨j, hji⟩) ≫ g = 𝟙 (X i) := by
      rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h2 : g ≫ (c⁻¹ • D.incl i ⟨j, hji⟩) = 𝟙 Y := by
      rw [← cancel_mono g, Category.assoc, h1, Category.comp_id, Category.id_comp]
    exact ⟨⟨c⁻¹ • D.incl i ⟨j, hji⟩, h2, h1⟩⟩

/-- A simple object that is a finite direct sum of members of a family is isomorphic to a
member of the family. -/
theorem exists_iso_of_simple {S : C} [Simple S] (D : Decomposition X S) :
    ∃ i, Nonempty (X i ≅ S) := by
  have hex : ∃ j, D.ι j ≠ 0 := by
    by_contra hcon
    apply id_nonzero S
    rw [← D.total]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [not_exists_not.mp hcon j, comp_zero]
  obtain ⟨j, hj⟩ := hex
  have : IsSplitMono (D.ι j) := IsSplitMono.mk' ⟨D.π j, D.ι_π j⟩
  have : IsIso (D.ι j) := isIso_of_mono_of_nonzero hj
  exact ⟨D.idx j, ⟨asIso (D.ι j)⟩⟩

/-- Distinct members of a Hom-orthogonal family with nonzero identities are not isomorphic. -/
theorem isEmpty_iso_of_homOrthogonal (o : HomOrthogonal X) {i j : I} (hij : i ≠ j)
    (hX : 𝟙 (X i) ≠ 0) : IsEmpty (X i ≅ X j) := by
  refine ⟨fun e => hX ?_⟩
  rw [← e.hom_inv_id, o.eq_zero hij e.hom, zero_comp]

/-- A decomposed object is the vertex of a bilimit bicone over its summands. -/
theorem Decomposition.exists_bicone {Z : C} (D : Decomposition X Z) :
    ∃ b : Bicone (fun j : Fin D.n => X (D.idx j)), b.pt = Z ∧ Nonempty b.IsBilimit := by
  classical
  refine ⟨{ pt := Z, π := D.π, ι := D.ι, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ D.total⟩⟩
  by_cases h : j = j'
  · subst h
    simp [D.ι_π]
  · rw [dite_eq_right h, D.ι_π_ne j j' h]

end CategoryTheory.Semisimple
