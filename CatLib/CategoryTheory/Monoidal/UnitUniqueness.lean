/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Uniqueness of a unit with invertible multiplication -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- For an object with invertible multiplication, a comparison with the chosen
unit preserves multiplication precisely when its left whiskering is prescribed. -/
private theorem unit_comparison_iff {I : C} (m : I ⊗ I ≅ I) (e : I ≅ 𝟙_ C) :
    m.hom ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ (ρ_ (𝟙_ C)).hom ↔
      I ◁ e.hom = m.hom ≫ (ρ_ I).inv := by
  rw [tensorHom_def', Category.assoc, rightUnitor_naturality]
  rw [← Category.assoc, cancel_mono]
  constructor
  · intro h
    rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A cancellable idempotent object is uniquely isomorphic to the chosen tensor
unit through an isomorphism preserving the two multiplications (EGNO 2.2.6). -/
theorem existsUnique_unit_comparison {I : C} (m : I ⊗ I ≅ I)
    [(tensorLeft I).Full] [(tensorLeft I).Faithful] :
    ∃! e : I ≅ 𝟙_ C, m.hom ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ (ρ_ (𝟙_ C)).hom := by
  let F := tensorLeft I
  let q : F.obj I ≅ F.obj (𝟙_ C) := m ≪≫ (ρ_ I).symm
  let e := F.preimageIso q
  have he : I ◁ e.hom = m.hom ≫ (ρ_ I).inv := F.map_preimage q.hom
  refine ⟨e, (unit_comparison_iff m e).2 he, fun f hf => ?_⟩
  apply Iso.ext
  exact F.map_injective (((unit_comparison_iff m f).1 hf).trans he.symm)

/-- A composite of two comparisons of unit multiplications is again a comparison. -/
private theorem unit_comparison_trans {I J K : C} (m : I ⊗ I ⟶ I) (n : J ⊗ J ⟶ J)
    (o : K ⊗ K ⟶ K) (e : I ≅ J) (f : J ≅ K)
    (he : m ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ n)
    (hf : n ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ o) :
    m ≫ (e ≪≫ f).hom = ((e ≪≫ f).hom ⊗ₘ (e ≪≫ f).hom) ≫ o := by
  simp only [Iso.trans_hom, ← Category.assoc, he]
  rw [Category.assoc, hf, ← Category.assoc, tensorHom_comp_tensorHom]

/-- EGNO 2.2.6 for any two units over the same tensor product. Full faithfulness
of left tensoring suffices for the two cancellability hypotheses. -/
theorem existsUnique_unitIso {I J : C} (m : I ⊗ I ≅ I) (n : J ⊗ J ≅ J)
    [(tensorLeft I).Full] [(tensorLeft I).Faithful] [(tensorLeft J).Full] [(tensorLeft J).Faithful] :
    ∃! e : I ≅ J, m.hom ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ n.hom := by
  obtain ⟨i, hi, unique⟩ := existsUnique_unit_comparison m
  obtain ⟨j, hj, _⟩ := existsUnique_unit_comparison n
  have hinv : (ρ_ (𝟙_ C)).hom ≫ j.inv = (j.inv ⊗ₘ j.inv) ≫ n.hom := by
    apply (cancel_mono j.hom).mp
    simp [Category.assoc, hj, tensorHom_comp_tensorHom_assoc]
  refine ⟨i ≪≫ j.symm, unit_comparison_trans _ _ _ i j.symm hi hinv, fun e he => ?_⟩
  have h := unique (e ≪≫ j) (unit_comparison_trans _ _ _ e j he hj)
  apply Iso.ext
  rw [← h]
  simp

end CatLib
