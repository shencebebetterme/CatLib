/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Central algebras: tensor categories with a central structure over a pair of braided tensor
categories, the 1-morphisms of the Morita theory of braided tensor categories.
-/
public import CatLib.CategoryTheory.Monoidal.PairSections
public import CatLib.TensorCategory.ProdBraided

/-! # Reassembling a braided tensor functor from its two restrictions -/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory MonoidallyIsomorphic
set_option backward.isDefEq.respectTransparency false
variable {C D Z : Type*} [Category* C] [Category* D] [Category* Z]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory Z]

/-- Each pair is the product of the two unit sections. -/
def pairUnitIso : (Prod.sectL C (𝟙_ D)).prod (Prod.sectR (𝟙_ C) D) ⋙
    tensor (C × D) ≅ 𝟭 (C × D) :=
  NatIso.ofComponents (fun p => (ρ_ p.1).prod (λ_ p.2)) fun {p q} f => by
    apply Prod.ext
    · change (f.1 ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f.1
      rw [tensorHom_id, rightUnitor_naturality]
    · change (𝟙 _ ⊗ₘ f.2) ≫ (λ_ _).hom = (λ_ _).hom ≫ f.2
      rw [id_tensorHom, leftUnitor_naturality]

/-- Tensor comparison followed by the two unitors. -/
def prodSectIso (F : C × D ⥤ Z) [F.Monoidal] :
    (Prod.sectL C (𝟙_ D) ⋙ F).prod (Prod.sectR (𝟙_ C) D ⋙ F) ⋙ tensor Z ≅ F :=
  Functor.isoWhiskerLeft ((Prod.sectL C (𝟙_ D)).prod (Prod.sectR (𝟙_ C) D))
    (tensorComparison F) ≪≫ Functor.isoWhiskerRight pairUnitIso F

attribute [local instance] productBraiding
variable [BraidedCategory C] [BraidedCategory D]

theorem pairUnitIso_isMonoidal : (pairUnitIso (C := C) (D := D)).hom.IsMonoidal := by
  refine isMonoidal_of_tensor _ fun p q => ?_
  apply Prod.ext
  · change (tensorμ p.1 (𝟙_ C) q.1 (𝟙_ C) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫
      (ρ_ (p.1 ⊗ q.1)).hom = ((ρ_ p.1).hom ⊗ₘ (ρ_ q.1).hom) ≫ 𝟙 _
    rw [Category.comp_id, Category.assoc, id_tensorHom, rightUnitor_monoidal]
  · change (tensorμ (𝟙_ D) p.2 (𝟙_ D) q.2 ≫ ((λ_ (𝟙_ D)).hom ⊗ₘ 𝟙 _)) ≫
      (λ_ (p.2 ⊗ q.2)).hom = ((λ_ p.2).hom ⊗ₘ (λ_ q.2).hom) ≫ 𝟙 _
    rw [Category.comp_id, Category.assoc, tensorHom_id, leftUnitor_monoidal]

theorem prodSectIso_isMonoidal [BraidedCategory Z] {F : C × D ⥤ Z} [F.Monoidal]
    (h : IsProdBraided F) : (prodSectIso F).hom.IsMonoidal := by
  let : F.Braided := { braided := fun p q => h p.1 q.1 p.2 q.2 }
  have := pairUnitIso_isMonoidal (C := C) (D := D)
  have := tensorComparison_isMonoidal F
  let K := (Prod.sectL C (𝟙_ D)).prod (Prod.sectR (𝟙_ C) D)
  have h₁ := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerLeft K (tensorComparison F).hom)
  have h₂ := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight (pairUnitIso (C := C) (D := D)).hom F)
  refine isMonoidal_of_tensor _ fun p q => ?_
  have a := h₁ p q
  have b := h₂ p q
  simp only [Functor.LaxMonoidal.comp_μ, Functor.id_obj, Functor.LaxMonoidal.id_μ, Functor.map_id, Category.comp_id] at b
  unfold prodSectIso
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
    ← tensorHom_comp_tensorHom_assoc]
  simp only [K, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.map_comp,
    Functor.comp_obj, Category.assoc] at a b ⊢
  rw [← Functor.map_comp_assoc] at a
  rw [Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, ← b]
  exact (reassoc_of% a) _

end CatLib.TensorCategory
