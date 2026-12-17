/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:01:42 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Extending transformations from simple objects

For additive functors out of a semisimple category, compatible components
on simple representatives extend to a unique natural transformation. The
compatibility on each division algebra of simple endomorphisms allows
arbitrary ground fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]

private theorem projection_after_map {n : ℕ} {v : Fin n → C} {X : C} (e : X ≅ ⨁ v) (j : Fin n) :
    (F.mapIso e ≪≫ F.mapBiproduct v).hom ≫ biproduct.π _ j = F.map (e.hom ≫ biproduct.π v j) := by
  change (F.map e.hom ≫ F.biproductComparison v) ≫ _ = _
  rw [Category.assoc, F.biproductComparison_π, F.map_comp]

/-- A map from `F(X)` is determined on the simple summands of `X`. -/
theorem map_ext_simple {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (ss : IsFiniteSemisimple X)
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), F.map a ≫ f = F.map a ≫ g) : f = g := by
  obtain ⟨n, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  let W (j : Fin n) := (v j).rep
  let t := F.mapIso e ≪≫ F.mapBiproduct W
  apply (cancel_epi t.inv).mp
  apply biproduct.hom_ext'
  intro j
  have hi : biproduct.ι _ j ≫ t.inv = F.map (biproduct.ι W j ≫ e.inv) := by
    change biproduct.ι _ j ≫ F.biproductComparison' W ≫ F.map e.inv = _
    rw [← Category.assoc, F.ι_biproductComparison', F.map_comp]
  simpa only [← Category.assoc, hi] using h (v j) (biproduct.ι W j ≫ e.inv)

/-- Compatible component maps on simples extend across a decomposition of `X`. -/
theorem exists_component_on_simples (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) (natural : ∀ i j (f : i.rep ⟶ j.rep), F.map f ≫ u j = u i ≫ G.map f)
    (X : C) (ss : IsFiniteSemisimple X) :
    ∃ t : F.obj X ⟶ G.obj X, ∀ (i : SimpleClass C) (a : i.rep ⟶ X),
      F.map a ≫ t = u i ≫ G.map a := by
  obtain ⟨n, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  let W (j : Fin n) := (v j).rep
  let t := F.mapIso e ≪≫ F.mapBiproduct W
  let t' := G.mapIso e ≪≫ G.mapBiproduct W
  refine ⟨t.hom ≫ biproduct.map (f := F.obj ∘ W) (g := G.obj ∘ W) (fun j => u (v j)) ≫ t'.inv, fun i a => ?_⟩
  apply (cancel_mono t'.hom).mp
  apply biproduct.hom_ext
  intro j
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [biproduct.map_π]
  rw [← Category.assoc t.hom, projection_after_map, projection_after_map]
  simpa only [← F.map_comp_assoc, ← G.map_comp] using natural i (v j) (a ≫ e.hom ≫ biproduct.π W j)

variable (ss : ∀ X : C, IsFiniteSemisimple X)
  (u : ∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep)
  (natural : ∀ i j (f : i.rep ⟶ j.rep), F.map f ≫ u j = u i ≫ G.map f)

/-- Extend `u_i : F(S_i) → G(S_i)` across finite sums of simples. -/
def extend : F ⟶ G where
  app X := (exists_component_on_simples F G u natural X (ss X)).choose
  naturality X Y f := by
    apply map_ext_simple F (ss X)
    intro i a
    have hx := (exists_component_on_simples F G u natural X (ss X)).choose_spec i a
    have hy := (exists_component_on_simples F G u natural Y (ss Y)).choose_spec i (a ≫ f)
    rw [← Category.assoc, ← F.map_comp, hy, G.map_comp, ← Category.assoc, ← hx, Category.assoc]

/-- The extension has the prescribed value at each chosen simple representative. -/
theorem extend_rep (i : SimpleClass C) : (extend F G ss u natural).app i.rep = u i := by
  have h := (exists_component_on_simples F G u natural i.rep (ss i.rep)).choose_spec i (𝟙 _)
  rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h
  exact h

end CatLib.Semisimple
