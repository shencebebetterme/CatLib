/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Full subcategories of semisimple categories that are stable under direct summands and
finite direct sums.
-/
public import Canon.Lemmas.SemisimpleAbelian.Fusion
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

@[expose] public section
/-! # Full subcategories of semisimple categories -/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section Lift

variable {C : Type u} [Category.{v} C] [Preadditive C] (K : ObjectProperty C)

/-- The morphism of `C` under a finite sum of morphisms of a full subcategory is the sum
of the morphisms under the terms. -/
theorem fullSubcategory_sum_hom {α : Type*} (s : Finset α) {X Y : K.FullSubcategory}
    (f : α → (X ⟶ Y)) : (∑ a ∈ s, f a).hom = ∑ a ∈ s, (f a).hom :=
  K.ι.map_sum f s

/-- A morphism of a full subcategory that is non-zero is non-zero in the ambient
category. -/
theorem fullSubcategory_hom_ne_zero {X Y : K.FullSubcategory} {t : X ⟶ Y} (ht : t ≠ 0) :
    t.hom ≠ 0 := fun h => ht (by ext; exact h)

/-- A Schur class of the ambient category restricts to a Schur class of every full
subcategory. -/
theorem schur_fullSubcategory (Q : C → Prop)
    (schur : ∀ {S T : C}, Q S → Q T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    {S T : K.FullSubcategory} (hS : Q S.obj) (hT : Q T.obj) (t : S ⟶ T) (ht : t ≠ 0) :
    IsIso t :=
  (K.isIso_hom_iff t).1 (schur hS hT t.hom (fullSubcategory_hom_ne_zero K ht))

/-- A direct sum decomposition, in the ambient category, of an object of a full
subcategory that is stable under retracts is a direct sum decomposition in the
subcategory: the summands belong to it. -/
theorem exists_bicone_fullSubcategory [K.IsStableUnderRetracts] (Q : C → Prop)
    (X : K.FullSubcategory)
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, Q (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X.obj ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → K.FullSubcategory) (b : Bicone S),
      (∀ a, Q (S a).obj) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := h
  have hpt : K b.pt := K.prop_of_iso φ X.property
  have hK : ∀ a, K (S a) := fun a => ObjectProperty.IsStableUnderRetracts.of_bicone K S b hpt a
  let S' : Fin n → K.FullSubcategory := fun a => ⟨S a, hK a⟩
  let b' : Bicone S' :=
    { pt := ⟨b.pt, hpt⟩
      π := fun a => K.homMk (b.π a)
      ι := fun a => K.homMk (b.ι a)
      ι_π := fun a a' => by
        ext
        by_cases h : a = a'
        · subst h
          rw [dite_eq_left rfl]
          exact bicone_ι_π_self b a
        · rw [dite_eq_right h]
          exact bicone_ι_π_ne b h }
  refine ⟨n, S', b', hS, ⟨isBilimitOfTotal b' ?_⟩, ⟨K.isoMk φ⟩⟩
  ext
  rw [fullSubcategory_sum_hom]
  exact IsBilimit.total hb

end Lift

section Classes

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (K : ObjectProperty C) [K.IsStableUnderRetracts]

/-- In a locally finite semisimple category, an object of a full subcategory stable under
retracts is simple in the subcategory exactly when it is simple in the ambient
category. -/
theorem simple_fullSubcategory_iff [IsLocallyFinite k C] [IsSemisimple C]
    (X : K.FullSubcategory) : Simple X ↔ Simple X.obj := by
  have hdec := exists_cover_of_forall_bicone (fun Y : K.FullSubcategory => Simple Y.obj)
    fun Y => exists_bicone_fullSubcategory K (fun Z => Simple Z) Y
      (exists_bicone_simple k Y.obj)
  have schur := fun {S T : K.FullSubcategory} =>
    schur_fullSubcategory K (fun Z => Simple Z) (isIso_of_simple_of_isLocallyFinite k)
      (S := S) (T := T)
  constructor
  · intro hX
    obtain ⟨S, hS, ⟨φ⟩⟩ :=
      exists_iso_of_simple (fun Y : K.FullSubcategory => Simple Y.obj) schur hdec X
    have : Simple S.obj := hS
    exact Simple.of_iso (X := X.obj) (Y := S.obj) (K.ι.mapIso φ.symm)
  · intro hX
    refine simple_of_schur (fun Y : K.FullSubcategory => Simple Y.obj) schur hdec hX fun h0 => ?_
    apply Simple.not_isZero X.obj
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    exact congrArg InducedCategory.Hom.hom h0

variable [K.IsClosedUnderFiniteProducts]

end Classes

end SemisimpleAbelian
