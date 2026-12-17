/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:30:10 +08:00
-/
module

public import CatLib.FusionCategory.CentralizerColumns
public import CatLib.Modular.NormalizedVerlinde

/-! # Orthogonality of columns from different centralizer components -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CatLib.BraidedFusionTrace Module
open scoped Classical MonoidalLeftAction
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
local notation "D" => centralizerClasses k S.property
local instance : MonoidalLeftAction (D).Category C := TensorFunctor.leftAction (D).property.ι

/-- The inner product in the proof of 8.20.9, with the dual on the second column label. -/
def columnPair (Y Z : C) : k :=
  ∑ x : S.Label, squaredNormOfIso k (ψ.app x.val.rep) *
    (normalizedS k ψ x.val.rep Y * normalizedS k ψ x.val.rep (Zᘁ : C))

/-- Expand the product of the two column entries by 8.19.5 and interchange the finite sums. -/
theorem columnPair_eq_fusion_sum (Y Z : C) [Simple Y] [Simple Z] :
    S.columnPair ψ Y Z =
      ∑ w : SimpleClass C, normalizedFusion k ψ Y (Zᘁ : C) w.rep * S.weightedColumn ψ w.rep := by
  let := simple_rightDual k Z
  unfold columnPair weightedColumn
  simp_rw [normalizedS_product k ψ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- For different components, no simple in the centralizer can occur in Y ⊗ Z*. -/
theorem normalizedFusion_zero_of_different_components (y z w : SimpleClass C)
    (h : y ∉ simpleActionOrbit (D).Category z) (hw : ∀ U : S.Category, Centralizes U.obj w.rep) :
    normalizedFusion k ψ y.rep (z.repᘁ : C) w.rep = 0 := by
  let P := (D).property
  have supported : P w.rep := by
    change (centralizerClasses k S.property).property w.rep
    rw [centralizerClasses_property]
    exact fun U u => (hw ⟨U,u⟩).symm
  have zero (f : w.rep ⟶ y.rep ⊗ (z.repᘁ : C)) : f = 0 := by
    by_contra hf
    let e := tensorRightHomLinearEquiv k w.rep z.rep (z.repᘁ : C) y.rep
    have hg : e.symm f ≠ 0 := fun eq => hf (e.symm.map_eq_zero_iff.mp eq)
    exact h ⟨⟨w.rep,supported⟩,e.symm f,epi_of_nonzero_to_simple hg⟩
  let : Subsingleton (w.rep ⟶ y.rep ⊗ (z.repᘁ : C)) := ⟨fun f g => (zero f).trans (zero g).symm⟩
  unfold normalizedFusion
  rw [Subsingleton.elim (Linear.rightComp k w.rep _) (0 : Module.End k (w.rep ⟶ y.rep ⊗ (z.repᘁ : C))),
    map_zero, mul_zero]

/-- Orthogonality for distinct components; this implication holds in all characteristics. -/
theorem columnPair_zero_of_different_components (y z : SimpleClass C)
    (h : y ∉ simpleActionOrbit (D).Category z) : S.columnPair ψ y.rep z.rep = 0 := by
  rw [columnPair_eq_fusion_sum]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : ∀ U : S.Category, Centralizes U.obj w.rep
  · rw [S.normalizedFusion_zero_of_different_components ψ y z w h hw, zero_mul]
  · rw [S.weightedColumn_eq_zero_of_not_centralizes ψ hw, mul_zero]

end CatLib.ClosedSimpleClasses
