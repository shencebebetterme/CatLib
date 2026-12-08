module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # The central restriction Gram matrix from a numbered fusion table -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Each entry of the restriction Gram matrix is a quadratic expression
in the ordinary fusion coefficients, with no duality convention on the numbering. -/
theorem induction_gram_numbered {n : ℕ} (e : Fin n ≃ SimpleClass C) (i j : Fin n) :
    (∑ b : SimpleClass (Center C), restrictionCoeff ℂ (Center.forget C) (e i) b *
      restrictionCoeff ℂ (Center.forget C) (e j) b) =
    ∑ l, ∑ k, categoryTable ℂ e i l k * categoryTable ℂ e l j k := by
  rw [induction_gram_tensor,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  have block := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) ((e i).rep ⊗ (e l).rep) ((e l).rep ⊗ (e j).rep)
  change Module.finrank ℂ ((e i).rep ⊗ (e l).rep ⟶ (e l).rep ⊗ (e j).rep) = _ at block
  rw [block, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  change _ * Module.finrank ℂ (((e i).rep ⊗ (e l).rep) ⟶ (e k).rep) = _
  rw [←simple_hom_finrank_swap ℂ (e k).rep ((e i).rep ⊗ (e l).rep)]
  exact Nat.mul_comm ..

end CatLib.FusionCenter
