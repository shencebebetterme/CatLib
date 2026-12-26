/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.BiadditiveExtension.
-/
module
public import CatLib.CategoryTheory.Semisimple.BiadditiveExtension

@[expose] public section
/-! # Natural transformations between biadditive functors on decomposed objects -/

namespace CategoryTheory.Semisimple

open Limits CategoryTheory.Prod

universe v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

variable {I₁ : Type w₁} {I₂ : Type w₂} {X₁ : I₁ → C₁} {X₂ : I₂ → C₂} {P Q : C₁ × C₂ ⥤ E}

/-- **Extension of natural families.** Let every object of `C₁` and of `C₂` be a finite direct
sum of members of the families `X₁` and `X₂`, and let `P` and `Q` be biadditive functors on
`C₁ × C₂`. A family of morphisms `t i j : P (X₁ i, X₂ j) ⟶ Q (X₁ i, X₂ j)` that is natural
with respect to the morphisms between members of the families consists of the components of a
natural transformation `P ⟶ Q`. -/
theorem exists_natTrans_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) (hQ : IsBiadditive Q)
    (t : ∀ i j, P.obj (X₁ i, X₂ j) ⟶ Q.obj (X₁ i, X₂ j))
    (ht : ∀ {i i' : I₁} {j j' : I₂} (u : X₁ i ⟶ X₁ i') (v : X₂ j ⟶ X₂ j'),
      P.map (u ×ₘ v) ≫ t i' j' = t i j ≫ Q.map (u ×ₘ v)) :
    ∃ τ : P ⟶ Q, ∀ i j, τ.app (X₁ i, X₂ j) = t i j := by
  let D₁ : ∀ Z : C₁, Decomposition X₁ Z := fun Z => (h₁ Z).some
  let D₂ : ∀ Z : C₂, Decomposition X₂ Z := fun Z => (h₂ Z).some
  let app : ∀ Z : C₁ × C₂, P.obj Z ⟶ Q.obj Z := fun Z =>
    ∑ a, ∑ b, P.map ((D₁ Z.1).π a ×ₘ (D₂ Z.2).π b) ≫ t _ _ ≫
      Q.map ((D₁ Z.1).ι a ×ₘ (D₂ Z.2).ι b)
  have key : ∀ (Z₁ : C₁) (Z₂ : C₂) {i : I₁} {j : I₂} (u : X₁ i ⟶ Z₁) (v : X₂ j ⟶ Z₂),
      P.map (u ×ₘ v) ≫ app (Z₁, Z₂) = t i j ≫ Q.map (u ×ₘ v) := by
    intro Z₁ Z₂ i j u v
    calc P.map (u ×ₘ v) ≫ app (Z₁, Z₂)
        = ∑ a, ∑ b, t i j ≫ Q.map (((u ≫ (D₁ Z₁).π a) ≫ (D₁ Z₁).ι a) ×ₘ
            ((v ≫ (D₂ Z₂).π b) ≫ (D₂ Z₂).ι b)) := by
          simp only [app, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have e1 : P.map (u ×ₘ v) ≫ P.map ((D₁ Z₁).π a ×ₘ (D₂ Z₂).π b) =
              P.map ((u ≫ (D₁ Z₁).π a) ×ₘ (v ≫ (D₂ Z₂).π b)) := (P.map_comp _ _).symm
          have e2 : Q.map ((u ≫ (D₁ Z₁).π a) ×ₘ (v ≫ (D₂ Z₂).π b)) ≫
                Q.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) =
              Q.map (((u ≫ (D₁ Z₁).π a) ≫ (D₁ Z₁).ι a) ×ₘ ((v ≫ (D₂ Z₂).π b) ≫ (D₂ Z₂).ι b)) :=
            (Q.map_comp _ _).symm
          rw [← Category.assoc, e1, ← Category.assoc, ht, Category.assoc, e2]
      _ = t i j ≫ Q.map (u ×ₘ v) := by
          simp only [← Preadditive.comp_sum]
          rw [← hQ.map_sum_sum, (D₁ Z₁).comp_total, (D₂ Z₂).comp_total]
  refine ⟨{ app := app, naturality := ?_ }, fun i j => ?_⟩
  · rintro ⟨Z₁, Z₂⟩ ⟨Z₁', Z₂'⟩ ⟨f, g⟩
    refine hP.hom_ext_of_decomposition (D₁ Z₁) (D₂ Z₂) fun a b => ?_
    have e1 : P.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) ≫ P.map (X := (Z₁, Z₂)) (Y := (Z₁', Z₂')) (f, g) =
        P.map (((D₁ Z₁).ι a ≫ f) ×ₘ ((D₂ Z₂).ι b ≫ g)) := (P.map_comp _ _).symm
    have e2 : Q.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) ≫ Q.map (X := (Z₁, Z₂)) (Y := (Z₁', Z₂')) (f, g) =
        Q.map (((D₁ Z₁).ι a ≫ f) ×ₘ ((D₂ Z₂).ι b ≫ g)) := (Q.map_comp _ _).symm
    rw [← Category.assoc, e1, key, ← Category.assoc, key, Category.assoc, e2]
  · have h := key (X₁ i) (X₂ j) (𝟙 _) (𝟙 _)
    rwa [← prod_id, P.map_id, Q.map_id, Category.id_comp, Category.comp_id] at h

/-- **Extension of natural families of isomorphisms.** Let every object of `C₁` and of `C₂` be
a finite direct sum of members of the families `X₁` and `X₂`, and let `P` and `Q` be biadditive
functors on `C₁ × C₂`. A family of isomorphisms `t i j : P (X₁ i, X₂ j) ≅ Q (X₁ i, X₂ j)` that
is natural with respect to the morphisms between members of the families consists of the
components of a natural isomorphism `P ≅ Q`. -/
theorem exists_natIso_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) (hQ : IsBiadditive Q)
    (t : ∀ i j, P.obj (X₁ i, X₂ j) ≅ Q.obj (X₁ i, X₂ j))
    (ht : ∀ {i i' : I₁} {j j' : I₂} (u : X₁ i ⟶ X₁ i') (v : X₂ j ⟶ X₂ j'),
      P.map (u ×ₘ v) ≫ (t i' j').hom = (t i j).hom ≫ Q.map (u ×ₘ v)) :
    ∃ τ : P ≅ Q, ∀ i j, τ.hom.app (X₁ i, X₂ j) = (t i j).hom := by
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_decomposition h₁ h₂ hP hQ (fun i j => (t i j).hom) ht
  obtain ⟨τ', hτ'⟩ := exists_natTrans_of_decomposition h₁ h₂ hQ hP (fun i j => (t i j).inv)
    fun {i i' j j'} u v => by
      rw [← cancel_epi (t i j).hom, ← Category.assoc, ← ht, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨⟨τ, τ', ?_, ?_⟩, hτ⟩
  · refine natTrans_ext_of_decomposition h₁ h₂ hP fun i j => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.hom_inv_id, NatTrans.id_app]
  · refine natTrans_ext_of_decomposition h₁ h₂ hQ fun i j => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.inv_hom_id, NatTrans.id_app]

end CategoryTheory.Semisimple
