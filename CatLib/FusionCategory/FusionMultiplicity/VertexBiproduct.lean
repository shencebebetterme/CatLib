/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:24:04 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Vertex

/-! # The resolution of a multiplicity-free product by its trivalent vertices -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory Limits CatLib.FusionChannels

variable {I : Type} [Fintype I] [DecidableEq I] (N : Rules I Unit) (k : Type) [Field k]
    (a b : I)

/-- Two maps out of a product agree if they agree on every allowed vertex. -/
theorem vertex_ext {X : GradedVec k I}
    {f g : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ X}
    (h : ∀ c, N.allows a b c () → N.vertex k a b c ≫ f = N.vertex k a b c ≫ g) :
    f = g := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro i j t hij u v
  by_cases hi : a = i
  · subst i
    by_cases hj : b = j
    · subst j
      have hu : u = u ⟨rfl⟩ • lineOne (k := k) a := by funext z; exact (mul_one _).symm
      have hv : v = v ⟨rfl⟩ • lineOne (k := k) b := by funext z; exact (mul_one _).symm
      have e := congrArg (fun p => component p c (lineOne c)) (h c hij)
      simp only [component_comp, vertex_generator] at e
      rw [hu, hv]
      simpa only [map_smul, LinearMap.smul_apply] using
        congrArg (fun w => v ⟨rfl⟩ • u ⟨rfl⟩ • w) e
    have hv : v = 0 := @Subsingleton.elim _ (GradedVec.line_off k hj) _ _
    simp [hv]
  have hu : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k hi) _ _
  simp [hu]

variable {J : Type} (e : J ↪ I) (outputs : ∀ c, N.allows a b c () ↔ c ∈ Set.range e)

/-- The legs are the specified vertex maps and projections. -/
def vertexBicone (outputs : ∀ c, N.allows a b c () ↔ c ∈ Set.range e) :
    Bicone (fun i => GradedVec.line k (e i)) where
  pt := N.tensor (GradedVec.line k a) (GradedVec.line k b)
  π j := N.vertexProj k a b (e j)
  ι j := N.vertex k a b (e j)
  ι_π i j := by
    by_cases h : i = j
    · subst j
      simp [(outputs (e i)).mpr ⟨i, rfl⟩]
    rw [dite_eq_right h]
    exact N.vertex_proj_off k a b _ _ (e.injective.ne h)

def vertexIsBilimit [Fintype J] :
    (N.vertexBicone k a b e outputs).IsBilimit := by
  classical
  apply isBilimitOfTotal
  change (∑ j, N.vertexProj k a b (e j) ≫ N.vertex k a b (e j)) = 𝟙 _
  apply N.vertex_ext
  intro c hc
  obtain ⟨i, rfl⟩ := (outputs c).mp hc
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, vertex_proj _ _ _ _ _ hc, Category.id_comp, Category.comp_id]
  · intro j _ hj
    rw [← Category.assoc, N.vertex_proj_off k a b _ _ (e.injective.ne (Ne.symm hj)), zero_comp]
  simp

end CatLib.FusionMultiplicity.Rules
