/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:39:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # Projective covers of arbitrary objects and finite direct sums

The cover of a finite sum is the sum of the covers. We use the criterion
that the kernel is killed by every map to a simple object, also useful
when proving exactness for the modules over a simple algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] (k : Type*) [Field k] [Linear k C]

include k in
/-- Covers exist for arbitrary objects in a finite abelian category. -/
theorem FiniteAbelianCategory.exists_projective_cover [FiniteAbelianCategory k C] (X : C) :
    ∃ (P : C) (p : P ⟶ X), IsProjectiveCover p := by
  classical
  obtain ⟨G, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator k (C := C)
  let pred (n : ℕ) := ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧ Module.finrank k (G ⟶ P) = n
  have ex : ∃ n, pred n := ⟨_, _, Projective.π X, inferInstance, inferInstance, rfl⟩
  obtain ⟨P,p,proj,ep,dim⟩ := Nat.find_spec ex
  exact ⟨P,p,isProjectiveCover_of_minimal k p sep (fun q _ _ => dim.trans_le
    (Nat.find_min' ex ⟨_,q,inferInstance,inferInstance,rfl⟩))⟩

namespace IsProjectiveCover
variable [LocallyFinite k C] {P X : C} {p : P ⟶ X}

include k in
/-- A map from a projective cover to a simple object factors through the cover. -/
theorem factors_to_simple (hp : IsProjectiveCover p) {S : C} [Simple S] (f : P ⟶ S) :
    ∃ g : X ⟶ S, p ≫ g = f := by
  have := hp.epi
  suffices h : kernel.ι p ≫ f = 0 from ⟨Abelian.epiDesc p f h, Abelian.comp_epiDesc ..⟩
  by_contra h
  have := epi_of_nonzero_to_simple h
  have := epi_of_epi (kernel.ι p) f
  have : Epi (kernel.ι f ≫ p) := by
    let q := cokernel.π (kernel.ι f ≫ p)
    have eq : kernel.ι f ≫ p ≫ q = 0 := by simp [q, ← Category.assoc]
    let g := Abelian.epiDesc f (p ≫ q) eq
    have hg : f ≫ g = p ≫ q := Abelian.comp_epiDesc ..
    have gz : g = 0 := (cancel_epi (kernel.ι p ≫ f)).mp (by simp [hg])
    apply Abelian.epi_of_cokernel_π_eq_zero
    change q = 0
    exact (cancel_epi p).mp (by rw [← hg, gz, comp_zero, comp_zero])
  have := hp.epi_of_comp k (kernel.ι f)
  exact h (by rw [show f = 0 from (cancel_epi (kernel.ι f)).mp (by simp), comp_zero])

include k in
/-- Conversely, surjectivity of precomposition on maps to simples detects a cover. -/
theorem of_factors_to_simple [Projective P] [Epi p]
    (h : ∀ i : SimpleClass C, ∀ f : P ⟶ i.rep, ∃ g : X ⟶ i.rep, p ≫ g = f) :
    IsProjectiveCover p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro Q q proj ep
  let t := Projective.factorThru q p
  refine ⟨t, ?_, Projective.factorThru_comp ..⟩
  apply epi_of_injective_precomp_simple t (LocallyFinite.finite_length (k := k) _)
  intro i f g eq
  obtain ⟨f', rfl⟩ := h i f
  obtain ⟨g', rfl⟩ := h i g
  have : f' = g' := (cancel_epi q).mp (by
    simpa only [← Category.assoc, t, Projective.factorThru_comp] using eq)
  rw [this]

include k in
/-- A finite direct sum of projective covers is a projective cover. -/
theorem biproduct_map {J : Type*} [Finite J] {P X : J → C} {p : ∀ i, P i ⟶ X i}
    (hp : ∀ i, IsProjectiveCover (p i)) : IsProjectiveCover (biproduct.map p) := by
  have (i : J) : Projective (P i) := (hp i).projective
  have (i : J) : Epi (p i) := (hp i).epi
  have := projective_biproduct P
  have : Epi (biproduct.map p) := by
    constructor
    intro Z f g eq
    apply biproduct.hom_ext'
    intro i
    apply (cancel_epi (p i)).mp
    rw [← biproduct.ι_map_assoc, ← biproduct.ι_map_assoc, eq]
  apply of_factors_to_simple k
  intro s f
  choose g hg using fun i => (hp i).factors_to_simple k (biproduct.ι P i ≫ f)
  refine ⟨biproduct.desc g, ?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_map_assoc, biproduct.ι_desc, hg]

end IsProjectiveCover
end CatLib
