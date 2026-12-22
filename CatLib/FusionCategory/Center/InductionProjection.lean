/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionTrace

/-! # Evaluating a diagonal crossing without the central structure

The projection to a conjugate summand is the adjoint transpose of universal
evaluation on its simple label. This gives a formula in the original
category for the last crossing appearing in the first-indicator trace.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

private theorem tensorRightMate_left {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {A T E X Y : C} (g : A ⟶ T ⊗ E) (π : E ⟶ Y ⊗ (Xᘁ : C)) :
    (tensorRightHomEquiv A X (Xᘁ) (T ⊗ Y)).symm (g ≫ T ◁ π ≫ (α_ T Y (Xᘁ : C)).inv) =
      g ▷ X ≫ (α_ T E X).hom ≫ T ◁ (tensorRightHomEquiv E X (Xᘁ) Y).symm π := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Compute any projected crossing of the induction end by a single
evaluation on the object T ⊗ i, followed by the ordinary rigid transpose. -/
theorem endCrossing_projection {A : C} (V T : C) (f : A ⟶ inductionEnd V) (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ V) ⊗ j.repᘁ
    f ▷ T ≫ (endCrossingIso k T V).hom ≫ T ◁ biproduct.π W i =
      (tensorRightHomEquiv (A ⊗ T) i.rep (i.repᘁ) (T ⊗ (i.rep ⊗ V)))
        ((α_ A T i.rep).hom ≫ (inductionEndEquiv k A V f).app (T ⊗ i.rep) ≫ (α_ T i.rep V).hom) ≫
          (α_ T (i.rep ⊗ V) (i.repᘁ : C)).hom := by
  intro W
  let E := inductionEnd V
  let β := (endCrossingIso k T V).hom
  let π := biproduct.π W i
  have ev : (tensorRightHomEquiv E i.rep (i.repᘁ) (i.rep ⊗ V)).symm π = (endEvaluation k V).app i.rep := by
    simpa only [endEvaluation, Category.id_comp] using (inductionEndEquiv_app_rep k (𝟙 E) i).symm
  apply (cancel_mono (α_ T (i.rep ⊗ V) (i.repᘁ : C)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (tensorRightHomEquiv (A ⊗ T) i.rep (i.repᘁ) (T ⊗ (i.rep ⊗ V))).symm.injective
  rw [Equiv.symm_apply_apply]
  change (tensorRightHomEquiv _ _ _ _).symm (f ▷ T ≫ β ≫ T ◁ π ≫ (α_ _ _ _).inv) = _
  rw [← Category.assoc (f ▷ T), tensorRightMate_left, ev, comp_whiskerRight, Category.assoc,
    endCrossing_evaluation k V T i.rep, associator_naturality_left_assoc, inductionEndEquiv_app]
  simp only [Category.assoc]

/-- Expanding evaluation of the universal family across a decomposition
requires only its components on the summands. -/
theorem endFamily_sum {A S V : C} (f : A ⟶ inductionEnd V) {n : ℕ}
    {B : Fin n → C} (e : S ≅ ⨁ B) :
    (inductionEndEquiv k A V f).app S = ∑ j,
      A ◁ (e.hom ≫ biproduct.π B j) ≫ (inductionEndEquiv k A V f).app (B j) ≫
        (biproduct.ι B j ≫ e.inv) ▷ V := by
  let π (j) := e.hom ≫ biproduct.π B j
  let ι (j) := biproduct.ι B j ≫ e.inv
  have total : ∑ j, π j ≫ ι j = 𝟙 S := by
    simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  let F := inductionEndEquiv k A V f
  have hn (j) : A ◁ π j ≫ F.app (B j) = F.app S ≫ (π j) ▷ V := F.naturality (π j)
  change F.app S = ∑ j, A ◁ π j ≫ F.app (B j) ≫ ι j ▷ V
  simp_rw [← Category.assoc, hn, Category.assoc, ← comp_whiskerRight]
  rw [← Preadditive.comp_sum, ← sum_whiskerRight, total, id_whiskerRight]
  exact (Category.comp_id _).symm

/-- On two distinct simple labels the universal family of an individual
conjugate summand vanishes. -/
theorem endFamily_component_ne (V : C) {i j : SimpleClass C} (hij : i ≠ j) :
    let W := fun b : SimpleClass C => (b.rep ⊗ V) ⊗ b.repᘁ
    (inductionEndEquiv k (W i) V (biproduct.ι W i)).app j.rep = 0 := by
  classical
  intro W
  rw [inductionEndEquiv_app_rep]
  change (tensorRightHomEquiv _ _ _ _).symm (biproduct.ι W i ≫ biproduct.π W j) = _
  simp [hij, tensorRightHomEquiv]

/-- On the matching label the component contracts the dual pair next to V. -/
theorem endFamily_component_self (V : C) (i : SimpleClass C) :
    let W := fun b : SimpleClass C => (b.rep ⊗ V) ⊗ b.repᘁ
    (inductionEndEquiv k (W i) V (biproduct.ι W i)).app i.rep =
      (α_ (i.rep ⊗ V) (i.repᘁ : C) i.rep).hom ≫ (i.rep ⊗ V) ◁ ε_ i.rep (i.repᘁ) ≫ (ρ_ _).hom := by
  intro W
  rw [inductionEndEquiv_app_rep]
  change (tensorRightHomEquiv _ _ _ _).symm (biproduct.ι W i ≫ biproduct.π W i) = _
  simp [tensorRightHomEquiv]

/-- The component indexed by i vanishes on objects without i as a summand. -/
theorem endFamily_component_zero (V X : C) (i : SimpleClass C) (h : ∀ f : i.rep ⟶ X, f = 0) :
    let W := fun l : SimpleClass C => (l.rep ⊗ V) ⊗ (l.repᘁ : C)
    (inductionEndEquiv k (W i) V (biproduct.ι W i)).app X = 0 := by
  intro W
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
  rw [endFamily_sum k _ e]
  apply Finset.sum_eq_zero
  intro l _
  by_cases he : i = v l
  · have z : biproduct.ι (fun t => (v t).rep) l ≫ e.inv = 0 := by
      rw [he] at h
      exact h _
    rw [z]
    simp
  · rw [endFamily_component_ne k V he]
    simp

/-- An induction crossing can go from i to j only when i occurs in T ⊗ j. -/
theorem endCrossing_block_zero (V T : C) (i j : SimpleClass C)
    (h : ∀ f : i.rep ⟶ T ⊗ j.rep, f = 0) :
    let W := fun l : SimpleClass C => (l.rep ⊗ V) ⊗ (l.repᘁ : C)
    biproduct.ι W i ▷ T ≫ (endCrossingIso k T V).hom ≫ T ◁ biproduct.π W j = 0 := by
  intro W
  rw [endCrossing_projection,endFamily_component_zero k V _ i h]
  simp [tensorRightHomEquiv]

end CatLib.FusionCenter
