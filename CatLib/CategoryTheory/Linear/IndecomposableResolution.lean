/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:59:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.LocalEndomorphisms
public import CatLib.CategoryTheory.Linear.SemisimpleCriterion

/-! # Indecomposable summands and full additive quotients

Finite-dimensional endomorphism spaces suffice to resolve an identity
through indecomposable objects. Under an additive functor, an indecomposable
image must already come from an indecomposable summand.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [Linear k C] [∀ X : C, FiniteDimensional k (X ⟶ X)]

include k in
/-- Resolve the identity as a sum of composites through indecomposables
without any kernel, length or smallness assumption. -/
theorem indecomposable_resolution (X : C) :
    ∃ (I : Type) (_ : Fintype I) (A : I → C), (∀ i, Indecomposable (A i)) ∧
      ∃ (u : ∀ i, A i ⟶ X) (p : ∀ i, X ⟶ A i), ∑ i, p i ≫ u i = 𝟙 X := by
  induction X using indecomposable_induction k (C := C) with
  | zero X z =>
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, z.eq_of_src _ _⟩
  | indec X h => exact ⟨Unit, inferInstance, fun _ => X, fun _ => h,
      fun _ => 𝟙 X, fun _ => 𝟙 X, by simp⟩
  | sum X A B e ia ib =>
    obtain ⟨I, fi, U, hu, u, p, a⟩ := ia
    obtain ⟨J, fj, V, hv, v, q, b⟩ := ib
    let W : I ⊕ J → C := Sum.elim U V
    let i : ∀ x, W x ⟶ X
      | .inl x => u x ≫ biprod.inl ≫ e.inv
      | .inr y => v y ≫ biprod.inr ≫ e.inv
    let r : ∀ x, X ⟶ W x
      | .inl x => e.hom ≫ biprod.fst ≫ p x
      | .inr y => e.hom ≫ biprod.snd ≫ q y
    refine ⟨I ⊕ J, inferInstance, W, Sum.rec hu hv, i, r, ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [i,r,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (p _) (u _), ← Category.assoc (q _) (v _)]
    rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, a, b, Category.id_comp,
      Category.id_comp, ← Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, biprod.total, Category.id_comp, e.hom_inv_id]

section
variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive]

include k in
/-- If the image is indecomposable, some indecomposable summand has the
same image. The other summands can have zero image. -/
theorem indecomposable_image_lift {X : C} (h : Indecomposable (F.obj X)) :
    ∃ A : C, Indecomposable A ∧ Nonempty (F.obj A ≅ F.obj X) := by
  induction X using indecomposable_induction k (C := C) with
  | zero X z => exact (h.1 (F.map_isZero z)).elim
  | indec X i => exact ⟨X,i,⟨Iso.refl _⟩⟩
  | sum X A B e ia ib =>
    let := preservesBinaryBiproducts_of_preservesBiproducts F
    let d := F.mapIso e ≪≫ F.mapBiprod A B
    have step {Y : C} (j : F.obj X ≅ F.obj Y)
        (s : Indecomposable (F.obj Y) → ∃ Z : C, Indecomposable Z ∧ Nonempty (F.obj Z ≅ F.obj Y)) :
        ∃ Z : C, Indecomposable Z ∧ Nonempty (F.obj Z ≅ F.obj X) := by
      have hy : Indecomposable (F.obj Y) :=
        ⟨fun z => h.1 (z.of_iso j), fun U V b => h.2 U V (j ≪≫ b)⟩
      obtain ⟨Z,hz,⟨i⟩⟩ := s hy
      exact ⟨Z,hz,⟨i ≪≫ j.symm⟩⟩
    rcases h.2 _ _ d with z|z
    · have : IsIso (biprod.snd : F.obj A ⊞ F.obj B ⟶ F.obj B) := by
        refine ⟨biprod.inr, ?_, biprod.inr_snd⟩
        apply biprod.hom_ext
        · exact z.eq_of_tgt _ _
        · simp
      exact step (d ≪≫ asIso biprod.snd) ib
    · have : IsIso (biprod.fst : F.obj A ⊞ F.obj B ⟶ F.obj A) := by
        refine ⟨biprod.inl, ?_, biprod.inl_fst⟩
        apply biprod.hom_ext
        · simp
        · exact z.eq_of_tgt _ _
      exact step (d ≪≫ asIso biprod.fst) ia

end
end CatLib
