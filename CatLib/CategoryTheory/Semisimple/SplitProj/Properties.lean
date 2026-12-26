/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.SplitProj.
-/
module
/-
Morphisms from a decomposed object to a member of a split family; finiteness of split families.
-/
public import CatLib.CategoryTheory.Semisimple.SplitProj

@[expose] public section
/-! # Morphisms into a member of a split family -/

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- The linear map from coefficient families to `Z ⟶ X i` taking the combination of the
projections to the summands of type `i`. -/
def projCombination [DecidableEq I] (D : Decomposition X Z) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) →ₗ[k] (Z ⟶ X i) where
  toFun c := ∑ t, c t • D.proj i t
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Composing an inclusion with a combination of projections reads off a coefficient. -/
theorem incl_comp_projCombination [DecidableEq I] (D : Decomposition X Z) (i : I)
    (c : {j : Fin D.n // D.idx j = i} → k) (t : {j : Fin D.n // D.idx j = i}) :
    D.incl i t ≫ D.projCombination i c = c t • 𝟙 (X i) := by
  change D.incl i t ≫ (∑ s, c s • D.proj i s) = c t • 𝟙 (X i)
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [Linear.comp_smul, D.incl_proj, ite_eq_left rfl]
  · intro s _ hs
    rw [Linear.comp_smul, D.incl_proj, ite_eq_right (Ne.symm hs), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The projections to the summands of type `i` form a basis of `Z ⟶ X i`: the combination map
is a linear equivalence. -/
noncomputable def projEquiv [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) ≃ₗ[k] (Z ⟶ X i) :=
  LinearEquiv.ofBijective (D.projCombination i) <| by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext t
      have h := D.incl_comp_projCombination i c t
      rw [hc, Limits.comp_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_right (h0 i)
    · intro f
      obtain ⟨c, hc⟩ := D.exists_eq_sum_smul_proj o hs f
      exact ⟨c, hc.symm⟩

end Decomposition

end CategoryTheory.Semisimple
