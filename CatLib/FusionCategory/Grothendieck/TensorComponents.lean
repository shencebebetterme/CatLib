/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:56:05 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Tensor multiplicities on arbitrary sums of simples

The table of simple products extends trilinearly to the dimensions of
maps into a tensor product, expressed in additive coordinates.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {n : ℕ}

def FusionTable.tensorHomDimension (t : FusionTable n) (x y z : Fin n → ℕ) : ℕ :=
  ∑ i, x i * ∑ j, y j * ∑ l, t i j l * z l

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (e : Fin n ≃ SimpleClass C)

theorem fusionMultiplicity_components (X Y Z : C) :
    fusionMultiplicity k X Y Z =
    (categoryTable k e).tensorHomDimension
      (fun i => Module.finrank k ((e i).rep ⟶ X))
      (fun j => Module.finrank k ((e j).rep ⟶ Y))
      (fun l => Module.finrank k ((e l).rep ⟶ Z)) := by
  let := SimpleClass.fintype k C
  refine (hom_finrank_map_eq_sum_simples k (tensorRight Y) Z X).trans ?_
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (_ * ·)
  refine (hom_finrank_map_eq_sum_simples k (tensorLeft (e i).rep) Z Y).trans ?_
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ * ·)
  refine (hom_finrank_map_eq_sum_simples k (𝟭 C) Z ((e i).rep ⊗ (e j).rep)).trans ?_
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (_ * ·) (simple_hom_finrank_swap k (e l).rep Z).symm

end CatLib
