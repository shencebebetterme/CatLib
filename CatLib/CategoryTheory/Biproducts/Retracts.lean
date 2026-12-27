/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract

/-! # Finite biproducts from orthogonal summands

Split idempotents suffice to recover actual biproducts from
orthogonal retractions, in particular along an additive functor
whose values contain every object as a retract.
-/

@[expose] public section
namespace CategoryTheory
open Limits
universe v u v₁ u₁ v₂ u₂

/-- An idempotent complete category has direct sums if every finite family of objects is a family of
complementary summands of an object. -/
theorem hasFiniteBiproducts_of_orthogonal {C : Type u} [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C]
    (h : ∀ (n : ℕ) (f : Fin n → C), ∃ (P : C) (i : ∀ j, f j ⟶ P) (p : ∀ j, P ⟶ f j),
      (∀ j, i j ≫ p j = 𝟙 _) ∧ ∀ j j', j ≠ j' → i j ≫ p j' = 0) : HasFiniteBiproducts C :=
  ⟨fun n => ⟨fun f => by
    obtain ⟨P, i, p, h₁, h₀⟩ := h n f
    have key (j : Fin n) : i j ≫ ∑ j', p j' ≫ i j' = i j := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [reassoc_of% h₁ j]
      · intro j' _ hj
        rw [reassoc_of% h₀ j j' hj.symm, zero_comp]
      · simp
    obtain ⟨Q, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split P (∑ j, p j ≫ i j) (by
      simp only [Preadditive.sum_comp, Category.assoc, key])
    let B : Bicone f :=
      { pt := Q
        π := fun j => a ≫ p j
        ι := fun j => i j ≫ b
        ι_π := fun j j' => by
          rw [Category.assoc, ← Category.assoc b, ← Category.assoc, hba, key]
          split_ifs with hj
          · subst hj
            exact h₁ j
          · exact h₀ j j' hj }
    have hB : ∑ j, B.π j ≫ B.ι j = a ≫ (∑ j, p j ≫ i j) ≫ b := by
      simp only [B, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine HasBiproduct.mk ⟨B, isBilimitOfTotal B (hB.trans ?_)⟩
    rw [← hba, Category.assoc, hab, Category.comp_id]
    exact hab⟩⟩

/-- An idempotent complete category has direct sums if its objects are retracts of the values of an
additive functor from a category with direct sums. -/
theorem hasFiniteBiproducts_of_retracts {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [HasFiniteBiproducts A] {C : Type u₂} [Category.{v₂} C] [Preadditive C] [IsIdempotentComplete C]
    (K : A ⥤ C) [K.Additive] (h : ∀ c, ∃ a, Nonempty (Retract c (K.obj a))) :
    HasFiniteBiproducts C := by
  refine hasFiniteBiproducts_of_orthogonal fun n c => ?_
  choose a r using fun j => h (c j)
  refine ⟨K.obj (⨁ a), fun j => (r j).some.i ≫ K.map (biproduct.ι a j),
    fun j => K.map (biproduct.π a j) ≫ (r j).some.r, fun j => ?_, fun j j' hj => ?_⟩
  · rw [Category.assoc, ← K.map_comp_assoc, biproduct.ι_π_self, K.map_id, Category.id_comp,
      (r j).some.retract]
  · rw [Category.assoc, ← K.map_comp_assoc, biproduct.ι_π_ne _ hj, K.map_zero, zero_comp, comp_zero]

/-- A summand of a sum of values of an additive functor is a retract of a value. -/
theorem exists_retract_of_sum {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [HasFiniteBiproducts A] {C : Type u₂} [Category.{v₂} C] [Preadditive C] (K : A ⥤ C)
    [K.Additive] {c : C} {T : Type*} [Fintype T] {a : T → A} {s : ∀ t, c ⟶ K.obj (a t)}
    {r : ∀ t, K.obj (a t) ⟶ c} (h : ∑ t, s t ≫ r t = 𝟙 c) :
    ∃ b, Nonempty (Retract c (K.obj b)) := by
  classical
  have e (t t' : T) : (s t ≫ K.map (biproduct.ι a t)) ≫ K.map (biproduct.π a t') ≫ r t' =
      if t = t' then s t ≫ r t else 0 := by
    rw [Category.assoc, ← K.map_comp_assoc]
    split_ifs with ht
    · subst ht
      rw [biproduct.ι_π_self, K.map_id, Category.id_comp]
    · rw [biproduct.ι_π_ne _ ht, K.map_zero, zero_comp, comp_zero]
  refine ⟨⨁ a, ⟨⟨∑ t, s t ≫ K.map (biproduct.ι a t), ∑ t, K.map (biproduct.π a t) ≫ r t, ?_⟩⟩⟩
  rw [Preadditive.sum_comp, ← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun t' _ => e t t']
  simp

end CategoryTheory
