/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:26:34 +08:00
-/
module

public import CatLib.AlgebraicTopology.Realization.HomotopyAlongEdge

@[expose] public section

/-!
# Prescribing a homotopy on a subcomplex

The two sides of a simplicial horn encode a homotopy and a stationary path at its
endpoint. A filling prescribed on a subcomplex extends to a Kan target. The third side
then gives a new homotopy, with the prescribed restriction and unchanged endpoints.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen

namespace SSet

variable {X Y : SSet.{u}} {f g : X ⟶ Y} {K : X ⊗ Δ[1] ⟶ Y}

/-- A triangular deformation of a homotopy on a subcomplex extends to the whole
cylinder, keeping both ends fixed. -/
theorem exists_homotopy_of_relative_triangle [KanComplex Y]
    (h₀ : ι₀ ≫ K = f) (h₁ : ι₁ ≫ K = g) (A : X.Subcomplex)
    (T : (A : SSet) ⊗ Δ[2] ⟶ Y)
    (h₂T : (A : SSet) ◁ stdSimplex.δ 2 ≫ T = A.ι ▷ Δ[1] ≫ K)
    (h₀T : (A : SSet) ◁ stdSimplex.δ 0 ≫ T = fst _ _ ≫ A.ι ≫ g) :
    ∃ L : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ L = f ∧ ι₁ ≫ L = g ∧
      A.ι ▷ Δ[1] ≫ L = (A : SSet) ◁ stdSimplex.δ 1 ≫ T := by
  let C := Λ[2, (1 : Fin 3)]
  obtain ⟨H, H₀₁, H₁₂⟩ := (isPushout_whiskerLeft horn₂₁.isPushout X).exists_desc K
    (fst _ _ ≫ g)
    (by rw [whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, h₁,
      Category.assoc, ι₀_fst_assoc])
  obtain ⟨F, hH, hT, -⟩ := exists_extend A C (anodyneExtensions.horn_ι _)
    (p := Limits.terminal.from Y) H T (Limits.terminal.from _)
    (by
      apply (isPushout_whiskerLeft horn₂₁.isPushout (A : SSet)).hom_ext
      · rw [whisker_exchange_assoc, H₀₁, ← whiskerLeft_comp_assoc, horn.ι_ι, h₂T]
      · rw [whisker_exchange_assoc, H₁₂, ← whiskerLeft_comp_assoc, horn.ι_ι, h₀T,
          whiskerRight_fst_assoc])
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
  have h₂ : X ◁ stdSimplex.δ 2 ≫ F = K := by
    rw [← H₀₁, ← hH, ← whiskerLeft_comp_assoc, horn.ι_ι]
  have h₀' : X ◁ stdSimplex.δ 0 ≫ F = fst _ _ ≫ g := by
    rw [← H₁₂, ← hH, ← whiskerLeft_comp_assoc, horn.ι_ι]
  refine ⟨X ◁ stdSimplex.δ 1 ≫ F, ?_, ?_, ?_⟩
  · rw [← h₀, ← h₂]
    simp only [← Category.assoc, ι₀_whiskerLeft_δ]
    rfl
  · have h : ι₁ ≫ X ◁ stdSimplex.δ 0 ≫ F = g := by rw [h₀', ι₁_fst_assoc]
    rw [← h]
    simp only [← Category.assoc, ι₁_whiskerLeft_δ]
    rfl
  · rw [← whisker_exchange_assoc, hT]

/-- Restriction to the cylinder over a vertex is determined by one edge. -/
theorem restrict_verticalEdge (K : X ⊗ Δ[1] ⟶ Y) (i : X _⦋0⦌) :
    (Subcomplex.ofSimplex i).ι ▷ Δ[1] ≫ K =
      snd _ _ ≫ yonedaEquiv.symm (K.app (op ⦋1⦌) (verticalEdge i)) := by
  let A := Subcomplex.ofSimplex i
  have hp : A.ι ▷ Δ[1] = snd _ _ ≫ yonedaEquiv.symm (verticalEdge i) := by
    rw [show A.ι = const i from Subcomplex.ofSimplex_ι i]
    ext1
    · rw [whiskerRight_fst, Category.assoc, yonedaEquiv_symm_comp]
      change _ = _ ≫ yonedaEquiv.symm (X.σ 0 i)
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const,
        comp_const, comp_const]
    · rw [whiskerRight_snd, Category.assoc, yonedaEquiv_symm_comp]
      change _ = _ ≫ yonedaEquiv.symm (yonedaEquiv (𝟙 Δ[1]))
      rw [Equiv.symm_apply_apply, Category.comp_id]
  rw [hp, Category.assoc, yonedaEquiv_symm_comp]

/-- A homotopy whose edge at the base point bounds a triangle with two degenerate
sides can be replaced by a homotopy fixing the base point throughout. -/
theorem exists_based_homotopy_of_triangle [KanComplex Y]
    (h₀ : ι₀ ≫ K = f) (h₁ : ι₁ ≫ K = g) (i : X _⦋0⦌) (z : Y _⦋2⦌)
    (h₂ : Y.δ 2 z = K.app (op ⦋1⦌) (verticalEdge i))
    (h₀z : Y.δ 0 z = Y.σ 0 (g.app _ i))
    (h₁z : Y.δ 1 z = Y.σ 0 (f.app _ i)) :
    ∃ L : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ L = f ∧ ι₁ ≫ L = g ∧
      (Subcomplex.ofSimplex i).ι ▷ Δ[1] ≫ L = fst _ _ ≫ (Subcomplex.ofSimplex i).ι ≫ f := by
  let A := Subcomplex.ofSimplex i
  have d (φ : X ⟶ Y) : snd (A : SSet) Δ[1] ≫ yonedaEquiv.symm (Y.σ 0 (φ.app _ i)) =
      fst _ _ ≫ A.ι ≫ φ := by
    have e : yonedaEquiv.symm (Y.σ 0 (φ.app _ i)) = const (φ.app _ i) := by
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
    rw [e, show A.ι = const i from Subcomplex.ofSimplex_ι i, const_comp, comp_const, comp_const]
  obtain ⟨L, hL₀, hL₁, hL⟩ := exists_homotopy_of_relative_triangle h₀ h₁ A
    (snd _ _ ≫ yonedaEquiv.symm z)
    (by rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₂, restrict_verticalEdge])
    (by rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₀z, d])
  exact ⟨L, hL₀, hL₁, by rw [hL, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₁z, d]⟩

end SSet

end
