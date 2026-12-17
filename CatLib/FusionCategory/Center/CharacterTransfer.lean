/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeFusion

/-! # Character-weighted transfer on the induction of the unit -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.CharacterProjector
open CatLib.FusionCenter

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (χ : GrothendieckRing C →+* k)

/-- The transfer element weighted by the values of the character. -/
def transferSum : centralInductionObj k (𝟙_ C) ⟶ centralInductionObj k (𝟙_ C) :=
  ∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) • transferEnd k p i.rep

private theorem reciprocity (i l : SimpleClass C) :
    ∑ j : SimpleClass C, χ (GrothendieckRing.of j.rep) * (fusionMultiplicity k i.rep j.rep l.rep : k) =
      χ (GrothendieckRing.of (i.repᘁ : C)) * χ (GrothendieckRing.of l.rep) := by
  have tr (j : SimpleClass C) : fusionMultiplicity k i.rep j.rep l.rep =
      fusionMultiplicity k (i.repᘁ : C) l.rep j.rep :=
    (congrArg (fun M => (M : Matrix (SimpleClass C) (SimpleClass C) ℕ) j l) (fusionMatrix_rightDual k i.rep)).symm
  have eq : χ (GrothendieckRing.of ((i.repᘁ : C) ⊗ l.rep)) = ∑ j : SimpleClass C,
      (fusionMultiplicity k (i.repᘁ : C) l.rep j.rep : k) * χ (GrothendieckRing.of j.rep) := by
    rw [GrothendieckRing.of_eq_sum_simples k]
    simp [fusionMultiplicity, zsmul_eq_mul]
  rw [GrothendieckRing.of_tensor, map_mul] at eq
  calc
    _ = ∑ j : SimpleClass C, (fusionMultiplicity k (i.repᘁ : C) l.rep j.rep : k) * χ (GrothendieckRing.of j.rep) :=
      Finset.sum_congr rfl fun j _ => by rw [tr, mul_comm]
    _ = _ := eq.symm

/-- Right multiplication by a simple transfer acts by the character on its dual. -/
theorem transferSum_comp_dual (i : SimpleClass C) :
    transferSum p χ ≫ transferEnd k p i.rep = χ (GrothendieckRing.of (i.repᘁ : C)) • transferSum p χ := by
  unfold transferSum
  rw [Preadditive.sum_comp, Finset.smul_sum]
  simp_rw [Linear.smul_comp, transferEnd_fusion, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← Finset.sum_smul, reciprocity χ]

/-- For a dual-invariant character the eigenvalue is its value on the simple itself. -/
theorem transferSum_comp (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep)) (i : SimpleClass C) :
    transferSum p χ ≫ transferEnd k p i.rep = χ (GrothendieckRing.of i.rep) • transferSum p χ := by
  rw [transferSum_comp_dual, hdual]

end CatLib.CharacterProjector
