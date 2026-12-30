/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:17:44 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Channel
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Multiplicity-free test for admissibility

For a multiplicity-free object it suffices to find an isometric
inclusion of every occurring simple class. Distinct summands are
automatically orthogonal by Schur's lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}
  {s : D.SimpleForms} {X : C} {p : D.Form X}

/-- Check admissibility on a finite numbering of the simple channels. -/
theorem admissible_of_multiplicity_free {I : Type} [Fintype I] (e : I ≃ SimpleClass C)
    (m : ∀ i, Module.finrank ℂ ((e i).rep ⟶ X) ≤ 1)
    (g : ∀ i, Module.finrank ℂ ((e i).rep ⟶ X) = 1 → D.Isometric (s (e i)) p) :
    D.Admissible s p := by
  classical
  let J := {i : I // Module.finrank ℂ ((e i).rep ⟶ X) = 1}
  let v (j : J) := Classical.choice (g j.val j.property)
  refine ⟨{ index := J
            label := fun j => e j.val
            ι := fun j => (v j).i
            π := fun j => (v j).r
            total := ?_
            adj_ι := fun j => (v j).isometry_i
            adj_π := fun j => (v j).isometry_r }⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro k f
  obtain ⟨i,rfl⟩ := e.surjective k
  change f ≫ _ = f ≫ _
  by_cases hz : f = 0
  · simp [hz]
  have h : Module.finrank ℂ ((e i).rep ⟶ X) = 1 :=
    le_antisymm (m i) (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hz⟩)
  let j : J := ⟨i,h⟩
  rw [Preadditive.comp_sum,Fintype.sum_eq_single j]
  · have n : (v j).i ≠ 0 := fun eq => id_nonzero _ (by rw [← (v j).retract,eq,zero_comp])
    obtain ⟨z,a⟩ := (finrank_eq_one_iff_of_nonzero' _ n).mp h f
    rw [← a,Linear.smul_comp,← assoc,(v j).retract,id_comp,comp_id]
  · intro l ne
    have zero : f ≫ (v l).r = 0 := by
      by_contra n
      have := isIso_of_hom_simple n
      exact ne (Subtype.ext (e.injective (SimpleClass.eq_of_iso (asIso (f ≫ (v l).r))).symm))
    rw [← assoc,zero,zero_comp]

end CatLib.ContravariantTensor
