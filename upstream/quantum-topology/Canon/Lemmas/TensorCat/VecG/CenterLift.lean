/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces inside the Drinfeld centre of graded vector spaces, and the toric code.
-/
public import Canon.Lemmas.DrinfeldCenter.ToricSimples
public import Canon.Lemmas.TensorCat.VecG.Fusion
public import Canon.TensorCat.VecG.Braided
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
/-! # Graded vector spaces inside the Drinfeld centre of graded vector spaces -/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

section Cover

open Limits

universe w₁ w₂ w₃ w₄

/-- A full and faithful additive functor from an idempotent complete category with finite
biproducts is essentially surjective as soon as the identity of every object of the target is
a finite sum of morphisms through objects of its image. -/
theorem CategoryTheory.Functor.essSurj_of_sum_comp_eq_id {B : Type w₁} [Category.{w₂} B]
    {Z : Type w₃} [Category.{w₄} Z]
    [Preadditive B] [Preadditive Z] [HasFiniteBiproducts B] [IsIdempotentComplete B]
    (F : B ⥤ Z) [F.Additive] [F.Full] [F.Faithful]
    (hcover : ∀ Y : Z, ∃ (J : Type) (_ : Fintype J) (W : J → B)
      (π : ∀ j, Y ⟶ F.obj (W j)) (ι : ∀ j, F.obj (W j) ⟶ Y), ∑ j, π j ≫ ι j = 𝟙 Y) :
    F.EssSurj := by
  constructor
  intro Y
  obtain ⟨J, hJ, W, π, ι, h⟩ := hcover Y
  let _ : Fintype J := hJ
  classical
  let i : Y ⟶ F.obj (⨁ W) := ∑ j, π j ≫ F.map (biproduct.ι W j)
  let q : F.obj (⨁ W) ⟶ Y := ∑ j, F.map (biproduct.π W j) ≫ ι j
  have hiq : i ≫ q = 𝟙 Y := by
    simp only [i, q, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j' _ hne
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ hne, F.map_zero, zero_comp, comp_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  obtain ⟨p', hp'⟩ := F.map_surjective (q ≫ i)
  have hidem : p' ≫ p' = p' :=
    F.map_injective (by rw [F.map_comp, hp', Category.assoc, reassoc_of% hiq])
  obtain ⟨W', m, e, hme, hem⟩ := IsIdempotentComplete.idempotents_split (⨁ W) p' hidem
  refine ⟨W', ⟨⟨F.map m ≫ q, i ≫ F.map e, ?_, ?_⟩⟩⟩
  · have h1 : (F.map m ≫ q) ≫ i ≫ F.map e = F.map (m ≫ p' ≫ e) := by
      rw [F.map_comp, F.map_comp, hp']
      simp only [Category.assoc]
    rw [h1, ← hem, Category.assoc, hme, Category.comp_id, hme, F.map_id]
  · have h2 : (i ≫ F.map e) ≫ F.map m ≫ q = i ≫ F.map p' ≫ q := by
      rw [← hem, F.map_comp]
      simp only [Category.assoc]
    rw [h2, hp', Category.assoc, hiq, Category.comp_id, hiq]

end Cover
