/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:36:21 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-! # Flattening a two-stage biproduct

This is used for the two decompositions of a triple tensor product.
The isomorphisms allow different presentations of the intermediate
tensor products and of the outer object.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C]
    {I : Type*} {J : I → Type*} {A : I → C} {B : ∀ i, J i → C}
    {X : C} (u : Bicone A) (v : ∀ i, Bicone (B i)) (e : u.pt ≅ X)
    (d : ∀ i, A i ≅ (v i).pt)

/-- Substitute the inner bicone into each slot of the outer bicone. -/
def composeBicone : Bicone (fun z : Σ i, J i => B z.1 z.2) where
  pt := X
  ι z := (v z.1).ι z.2 ≫ (d z.1).inv ≫ u.ι z.1 ≫ e.hom
  π z := e.inv ≫ u.π z.1 ≫ (d z.1).hom ≫ (v z.1).π z.2
  ι_π := by
    rintro ⟨i,j⟩ ⟨i',j'⟩
    by_cases hi : i = i'
    · subst i'
      by_cases hj : j = j'
      · subst j'
        simp
      · have hn : (Sigma.mk i j : Σ i, J i) ≠ ⟨i,j'⟩ := by simpa using hj
        simp [hn,bicone_ι_π_ne (v i) hj]
    · have hn : (Sigma.mk i j : Σ i, J i) ≠ ⟨i',j'⟩ :=
        fun h => hi (congrArg Sigma.fst h)
      simp [hn,bicone_ι_π_ne_assoc u hi]

/-- Two successive biproduct decompositions give a biproduct over the
dependent sum of the index families. -/
def composeIsBilimit [Fintype I] [∀ i, Fintype (J i)]
    (hu : u.IsBilimit) (hv : ∀ i, (v i).IsBilimit) :
    (composeBicone u v e d).IsBilimit := by
  apply isBilimitOfTotal
  have inner (i : I) :
      (∑ j, (composeBicone u v e d).π ⟨i,j⟩ ≫ (composeBicone u v e d).ι ⟨i,j⟩) =
        e.inv ≫ (u.π i ≫ u.ι i) ≫ e.hom := by
    simp only [composeBicone,Category.assoc]
    rw [← Preadditive.comp_sum,← Preadditive.comp_sum,← Preadditive.comp_sum]
    simp_rw [← Category.assoc ((v i).π _) ((v i).ι _)]
    rw [← Preadditive.sum_comp,IsBilimit.total (hv i),Category.id_comp,Iso.hom_inv_id_assoc]
  rw [Fintype.sum_sigma]
  simp only [inner,← Preadditive.comp_sum,← Preadditive.sum_comp,IsBilimit.total hu,
    Category.id_comp,Iso.inv_hom_id]
  rfl

end CatLib.VerlindeTwo
