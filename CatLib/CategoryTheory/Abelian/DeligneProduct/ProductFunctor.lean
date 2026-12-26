/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.ProdBraided
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # The product functor of two braided functors with centralizing images -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal CategoryTheory.Limits TensorProduct

universe w v v₁ v₂ v₃ u₁ u₂ u₃ u₄ u₅

section Braided

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- In a braided monoidal category, if `A` and `B'` centralize each other then the interchange
`tensorμ`, followed by the braidings of `A` with `A'` and of `B` with `B'`, is the braiding of
`A ⊗ B` with `A' ⊗ B'` followed by the interchange. -/
theorem tensorμ_comp_tensorHom_braiding {A B A' B' : E} (h : Centralizes A B') :
    tensorμ A B A' B' ≫ ((β_ A A').hom ⊗ₘ (β_ B B').hom) =
      (β_ (A ⊗ B) (A' ⊗ B')).hom ≫ tensorμ A' B' A B := by
  have h' : A' ◁ (β_ A B').hom ▷ B ≫ A' ◁ (β_ B' A).hom ▷ B = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    simp only [Centralizes, doubleBraiding, Iso.trans_hom] at h
    rw [h, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  have hR : (β_ (A ⊗ B) (A' ⊗ B')).hom ≫ tensorμ A' B' A B =
      𝟙 _ ⊗≫ A ◁ (β_ B A').hom ▷ B' ⊗≫ (β_ A A').hom ▷ B ▷ B' ⊗≫ A' ◁ A ◁ (β_ B B').hom ⊗≫
        (A' ◁ (β_ A B').hom ▷ B ≫ A' ◁ (β_ B' A).hom ▷ B) ⊗≫ 𝟙 _ := by
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_left_hom]
    dsimp only [tensorμ]
    monoidal
  rw [hR, h']
  dsimp only [tensorμ]
  rw [tensorHom_def]
  monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- **The product of two braided functors with centralizing images is braided.** If
`F : C ⥤ E` and `G : D ⥤ E` are braided functors and every `F X` centralizes every `G Y`, then
the functor `(X, Y) ↦ F X ⊗ G Y` is braided for the direct product braiding of `C × D`. -/
theorem isProdBraided_prod_comp_tensor (F : C ⥤ E) (G : D ⥤ E) [F.Braided] [G.Braided]
    (h : ∀ (X : C) (Y : D), Centralizes (F.obj X) (G.obj Y)) :
    IsProdBraided ((F.prod G) ⋙ tensor E) := by
  intro X X' Y Y'
  have hμ : ∀ (X X' : C) (Y Y' : D), μ ((F.prod G) ⋙ tensor E) (X, Y) (X', Y') =
      tensorμ (F.obj X) (G.obj Y) (F.obj X') (G.obj Y') ≫ (μ F X X' ⊗ₘ μ G Y Y') := by
    intro X X' Y Y'
    rw [comp_μ]
    rfl
  rw [hμ, hμ]
  change (tensorμ _ _ _ _ ≫ (μ F X X' ⊗ₘ μ G Y Y')) ≫
    (F.map (β_ X X').hom ⊗ₘ G.map (β_ Y Y').hom) = _
  rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
    Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom, ← Category.assoc,
    tensorμ_comp_tensorHom_braiding (h X Y'), Category.assoc]
  rfl

end Braided

section Transport

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {C' : Type u₄} [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₅} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- **A Deligne product along equivalences of the factors.** If `T' : C' × D' ⥤ E` exhibits
`E` as the Deligne product of `C'` and `D'`, and `F : C ⥤ C'` and `G : D ⥤ D'` are linear
functors that are fully faithful and essentially surjective, then `(X, Y) ↦ T' (F X, G Y)`
exhibits `E` as the Deligne product of `C` and `D`. -/
theorem IsDeligneProduct.prod_comp {T' : C' × D' ⥤ E} (h : IsDeligneProduct k T')
    (F : C ⥤ C') (G : D ⥤ D') [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    [F.Full] [F.Faithful] [F.EssSurj] [G.Full] [G.Faithful] [G.EssSurj] :
    IsDeligneProduct k ((F.prod G) ⋙ T') := by
  refine ⟨h.hasFiniteBiproducts, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨e, he⟩ := h.exists_homEquiv (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')
    let eF : (X ⟶ X') ≃ₗ[k] (F.obj X ⟶ F.obj X') :=
      LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
    let eG : (Y ⟶ Y') ≃ₗ[k] (G.obj Y ⟶ G.obj Y') :=
      LinearEquiv.ofBijective (G.mapLinearMap k) ⟨G.map_injective, G.map_surjective⟩
    refine ⟨(TensorProduct.congr eF eG).trans e, fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    exact he (F.map f) (G.map g)
  · classical
    obtain ⟨n, A, B, b, ⟨hb⟩, ⟨i⟩⟩ := h.exists_biproduct Z
    let φ : ∀ j, (F.obj (F.objPreimage (A j)), G.obj (G.objPreimage (B j))) ≅ (A j, B j) :=
      fun j => Iso.prod (F.objObjPreimageIso (A j)) (G.objObjPreimageIso (B j))
    let b' : Bicone fun j => ((F.prod G) ⋙ T').obj (F.objPreimage (A j), G.objPreimage (B j)) :=
      { pt := b.pt
        π := fun j => b.π j ≫ T'.map (φ j).inv
        ι := fun j => T'.map (φ j).hom ≫ b.ι j
        ι_π := fun j j' => by
          by_cases hj : j = j'
          · subst hj
            rw [dite_eq_left rfl, eqToHom_refl, Category.assoc, ← Category.assoc (b.ι j), b.ι_π,
              dite_eq_left rfl, eqToHom_refl, Category.id_comp, ← T'.map_comp, Iso.hom_inv_id,
              T'.map_id]
            rfl
          · rw [dite_eq_right hj, Category.assoc, ← Category.assoc (b.ι j), b.ι_π, dite_eq_right hj,
              zero_comp, comp_zero] }
    refine ⟨n, fun j => F.objPreimage (A j), fun j => G.objPreimage (B j), b',
      ⟨isBilimitOfTotal b' ?_⟩, ⟨i⟩⟩
    have ht := IsBilimit.total hb
    simp only [b', Category.assoc]
    rw [← ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc (T'.map (φ j).inv), ← T'.map_comp, Iso.inv_hom_id, T'.map_id,
      Category.id_comp]

end Transport

end CatLib.TensorCategory
