/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.SequentialWeakEquivalence

@[expose] public section
/-! # Sequential colimits along ladders that commute up to homotopy -/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram

open HigherCat

/-- The inclusion of an end of a cylinder is an anodyne extension. -/
theorem anodyne_lift_id_const (X : SSet.{u}) (i : Fin 2) :
    SSet.anodyneExtensions (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :
      X ⟶ X ⊗ Δ[1]) := by
  obtain ⟨c, -⟩ := exists_comp_hornOne_ι_eq_const X i
  have : IsIso (lift (𝟙 X) c) :=
    ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by simp) (hornOne_hom_ext i _ _)⟩⟩
  have e : lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 X) c ≫ X ◁ Λ[1, i].ι := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, lift_fst_assoc, Category.id_comp]
  rw [e]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _)
    ((SSet.anodyneExtensions.horn_ι i).whiskerLeft X)

variable {F G : ℕ ⥤ SSet.{u}}

end CobordismProgram
