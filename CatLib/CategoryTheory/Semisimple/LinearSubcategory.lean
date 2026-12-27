/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Fully faithful functors onto classes closed under retracts and sums.
-/
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import CatLib.CategoryTheory.Linear.Semisimple
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
/-!
# Semisimple subcategories

A fully faithful linear functor into a finite semisimple category whose essential image is closed
under retracts and finite biproducts has a finite semisimple source, with simple objects the
objects sent to simple objects.

* `CategoryTheory.Linear.IsFiniteSemisimple.simple_iff_of_closed`: simple objects of the source.
* `CategoryTheory.Linear.IsFiniteSemisimple.of_closed`: the source is finite semisimple.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] (F : A ⥤ B) [F.Full] [F.Faithful] [F.Additive]
  (hretract : ∀ (X : A) (Y : B), Retract Y (F.obj X) → ∃ Z : A, Nonempty (F.obj Z ≅ Y))

include hretract in
/-- An object of the source is simple exactly when its image is. -/
theorem simple_iff_of_closed [CatLib.HasSchurDecomposition B] (X : A) : Simple (F.obj X) ↔ Simple X := by
  constructor
  · intro hX
    refine ⟨fun {Y} f _ => ⟨fun hi h0 => ?_, fun hf => ?_⟩⟩
    · subst h0
      have : IsIso (F.map (0 : Y ⟶ X)) := inferInstance
      rw [F.map_zero] at this
      exact Simple.not_isZero (F.obj X) ((IsZero.iff_id_eq_zero _).2 (by
        rw [← IsIso.inv_hom_id (0 : F.obj Y ⟶ F.obj X)]; exact comp_zero))
    · have hFf : F.map f ≠ 0 := fun h => hf (F.map_injective (h.trans (F.map_zero _ _).symm))
      obtain ⟨S, hS, ⟨ι, _, _⟩, hι⟩ := CatLib.HasSimpleBiproducts.exists_simple_retract_comp_ne_zero hFf
      have := CatLib.HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance hι
      have : IsSplitEpi f := IsSplitEpi.mk' ⟨F.preimage (inv (ι ≫ F.map f) ≫ ι),
        F.map_injective (by simp)⟩
      exact isIso_of_mono_of_isSplitEpi f
  · intro hX
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (F.obj X)
    let e := e₀.symm
    rcases n with _ | n
    · refine absurd ?_ (Simple.not_isZero X)
      rw [IsZero.iff_id_eq_zero]
      refine F.map_injective ?_
      have hz : 𝟙 b.pt = 0 := by rw [← IsBilimit.total hb]; simp
      rw [F.map_id, F.map_zero, ← e.inv_hom_id, ← Category.id_comp e.hom, hz, zero_comp, comp_zero]
    · let r : Retract (S 0) (F.obj X) :=
        ⟨b.ι 0 ≫ e.hom, e.inv ≫ b.π 0, by simp⟩
      obtain ⟨Z, ⟨i⟩⟩ := hretract X (S 0) r
      have : IsSplitMono (F.preimage (i.hom ≫ r.i)) :=
        IsSplitMono.mk' ⟨F.preimage (r.r ≫ i.inv), F.map_injective (by simp)⟩
      have hne : F.preimage (i.hom ≫ r.i) ≠ 0 := fun h0 => by
        have := congrArg (fun m => i.inv ≫ F.map m ≫ r.r) h0
        rw [F.map_preimage, F.map_zero, zero_comp, comp_zero, Category.assoc,
          Iso.inv_hom_id_assoc, r.retract] at this
        exact id_nonzero (S 0) this
      have := isIso_of_mono_of_nonzero hne
      have : IsIso (i.hom ≫ r.i) := by
        rw [← F.map_preimage (i.hom ≫ r.i)]; infer_instance
      have := hS 0
      exact Simple.of_iso ((asIso (i.hom ≫ r.i)).symm ≪≫ i)

variable (hsum : ∀ {n : ℕ} (X : Fin n → A), ∃ (Z : A) (b : Bicone fun i => F.obj (X i)),
  Nonempty b.IsBilimit ∧ Nonempty (F.obj Z ≅ b.pt))

include hretract hsum in
/-- The source of such a functor into a finite semisimple category is finite semisimple. -/
theorem of_closed {k : Type w} [Field k] [Linear k A] [Linear k B]
    [F.Linear k] (hB : Linear.IsFiniteSemisimple k B) : Linear.IsFiniteSemisimple k A := by
  have := hB.toIsSemisimpleCategory
  have lift : ∀ {n : ℕ} (X : Fin n → A) {Z : A} (b : Bicone fun i => F.obj (X i)),
      b.IsBilimit → (F.obj Z ≅ b.pt) → ∃ b' : Bicone X, Nonempty b'.IsBilimit ∧ b'.pt = Z := by
    intro n X Z b hb i
    classical
    let b' : Bicone X :=
      { pt := Z
        π := fun j => F.preimage (i.hom ≫ b.π j)
        ι := fun j => F.preimage (b.ι j ≫ i.inv)
        ι_π := fun j j' => F.map_injective (by
          by_cases h : j = j'
          · subst h; simp
          · simp [h, bicone_ι_π_ne b h]) }
    refine ⟨b', ⟨isBilimitOfTotal b' (F.map_injective ?_)⟩, rfl⟩
    simp only [b', F.map_sum, F.map_comp, F.map_preimage, F.map_id]
    calc _ = i.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ i.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = _ := by rw [IsBilimit.total hb]; simp
  have hp : HasFiniteBiproducts A :=
    HasFiniteBiproducts.mk fun n => ⟨fun X => by
      obtain ⟨Z, b, ⟨hb⟩, ⟨i⟩⟩ := hsum X
      obtain ⟨b', ⟨hb'⟩, -⟩ := lift X b hb i
      exact HasBiproduct.mk ⟨b', hb'⟩⟩
  have hi : IsIdempotentComplete A := ⟨fun X p hp => by
    obtain ⟨Y, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split (F.obj X) (F.map p)
      (by rw [← F.map_comp, hp])
    obtain ⟨Z, ⟨t⟩⟩ := hretract X Y ⟨i, e, h₁⟩
    exact ⟨Z, F.preimage (t.hom ≫ i), F.preimage (e ≫ t.inv),
      F.map_injective (by simp [reassoc_of% h₁]), F.map_injective (by simp [h₂])⟩⟩
  refine { decompose := fun X => ?_, isIso_of_ne_zero := ?_,
           finiteDimensional_hom := fun X Y => ?_, finite_simpleClasses := ?_ }
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (F.obj X)
    let e := e₀.symm
    choose Z hZ using fun j => hretract X (S j) ⟨b.ι j ≫ e.hom, e.inv ≫ b.π j, by simp⟩
    let i := fun j => (hZ j).some
    classical
    let b₁ : Bicone fun j => F.obj (Z j) :=
      { pt := b.pt
        π := fun j => b.π j ≫ (i j).inv
        ι := fun j => (i j).hom ≫ b.ι j
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h; simp
          · simp [h, bicone_ι_π_ne_assoc b h] }
    have hb₁ : b₁.IsBilimit := isBilimitOfTotal b₁ (by
      rw [← IsBilimit.total hb]
      simp [b₁])
    obtain ⟨b', hb', rfl⟩ := lift Z b₁ hb₁ e.symm
    exact ⟨n, Z, b', fun j => (simple_iff_of_closed F hretract (Z j)).1
      (have := hS j; Simple.of_iso (i j)), hb', ⟨Iso.refl _⟩⟩
  · intro X Y hX hY f hf
    have := CatLib.HasSchurDecomposition.isIso_of_ne_zero
      ((simple_iff_of_closed F hretract X).2 hX) ((simple_iff_of_closed F hretract Y).2 hY)
      (f := F.map f) (fun h0 => hf (F.map_injective (h0.trans (F.map_zero _ _).symm)))
    exact isIso_of_reflects_iso f F
  · have := hB.finiteDimensional_hom (F.obj X) (F.obj Y)
    exact FiniteDimensional.of_injective ((F.mapLinearMap k : (X ⟶ Y) →ₗ[k] _)) F.map_injective
  · have := hB.finite_simpleClasses
    exact Finite.of_injective _ (CatLib.SimpleClass.map_injective F
      (fun X => (simple_iff_of_closed F hretract X).2))

section Equivalence

variable {k : Type w} [Field k] [Linear k A] [Linear k B] (P : A ⥤ B)
  [P.IsEquivalence] [P.Additive] [P.Linear k]
include P

/-- A linear equivalence reflects finite semisimplicity. Its essential image
contains every retract and every finite biproduct. -/
theorem of_equivalence_target (hB : Linear.IsFiniteSemisimple k B) :
    Linear.IsFiniteSemisimple k A := by
  have := hB.toIsSemisimpleCategory
  exact of_closed P (fun _ Y _ => ⟨_, ⟨P.objObjPreimageIso Y⟩⟩)
    (fun _ => ⟨_, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨P.objObjPreimageIso _⟩⟩) hB

/-- A linear equivalence preserves finite semisimplicity. -/
theorem of_equivalence (hA : Linear.IsFiniteSemisimple k A) :
    Linear.IsFiniteSemisimple k B := by
  have : P.asEquivalence.functor.Additive := inferInstanceAs P.Additive
  have : P.asEquivalence.functor.Linear k := inferInstanceAs (P.Linear k)
  exact of_equivalence_target P.asEquivalence.inverse hA

end Equivalence

end CategoryTheory.Linear.IsFiniteSemisimple
