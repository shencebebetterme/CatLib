/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:50:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Pullback
public import CatLib.FusionCategory.Grading.HomogeneousPart

/-! # Homogeneous parts under a simple-preserving functor

Taking a homogeneous part before or after the functor gives the same
FP dimension, even when several source simples have the same image.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

theorem homogeneousPart_fpDim_pos_iff (g : G) (X : C) :
    0 < fusionFPDim k (γ.homogeneousPart g X).obj ↔
      ∃ i : SimpleClass C, (∃ f : i.rep ⟶ X, f ≠ 0) ∧ γ.degree i = g := by
  rw [γ.homogeneousPart_fpDim]
  let u (i : SimpleClass C) : ℝ := if γ.degree i = g then
    (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep else 0
  have nn (i : SimpleClass C) : 0 ≤ u i := by
    unfold u
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k i).le
    · exact le_rfl
  change 0 < ∑ i, u i ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => nn i)]
  simp only [Finset.mem_univ,true_and]
  apply exists_congr
  intro i
  unfold u
  by_cases e : γ.degree i = g
  · rw [ite_eq_left e,and_iff_left e,mul_pos_iff_of_pos_right (fusionFPDim_rep_pos k i),
      Nat.cast_pos,Module.finrank_pos_iff_exists_ne_zero]
  · simp [e]

/-- Detect a homogeneous object by the support of its dimension profile. -/
theorem component_iff_homogeneousPart_fpDim (g : G) (X : C) :
    γ.component k C g X ↔
      ∀ h, 0 < fusionFPDim k (γ.homogeneousPart h X).obj → h = g := by
  simp_rw [γ.homogeneousPart_fpDim_pos_iff]
  constructor
  · rintro m _ ⟨i,occ,rfl⟩
    exact m i occ
  · exact fun m i occ => m _ ⟨i,occ,rfl⟩

theorem homogeneousPart_rep_pos_iff (g : G) (i : SimpleClass C) :
    0 < fusionFPDim k (γ.homogeneousPart g i.rep).obj ↔ γ.degree i = g := by
  rw [γ.homogeneousPart_fpDim_pos_iff]
  constructor
  · rintro ⟨j,occ,rfl⟩
    exact (((γ.component_simple_rep _ i).mpr rfl) j occ).symm
  · rintro rfl
    exact ⟨i,⟨𝟙 _,id_nonzero _⟩,rfl⟩

theorem homogeneousPart_fpDim_iso (g : G) {X Y : C} (e : X ≅ Y) :
    fusionFPDim k (γ.homogeneousPart g X).obj = fusionFPDim k (γ.homogeneousPart g Y).obj :=
  fusionFPDim_iso k ((γ.homogeneousPart g X).congr (γ.homogeneousPart g Y) e)

/-- A tensor functor respects the gradings if and only if it preserves
the dimensions in all degrees. Neither faithfulness nor a comparison
of the ground fields is required. -/
theorem graded_iff_homogeneousPart_fpDim {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D G) (F : D ⥤ C) [F.Monoidal] [F.Additive] :
    (∀ i, γ.component k C (δ.degree i) (F.obj i.rep)) ↔
      ∀ g X, fusionFPDim k (γ.homogeneousPart g (F.obj X)).obj =
        fusionFPDim l (δ.homogeneousPart g X).obj := by
  refine ⟨fun h g X => γ.homogeneousPart_fpDim_map δ F h g X,fun h i => ?_⟩
  apply (γ.component_iff_homogeneousPart_fpDim _ _).mpr
  intro g hg
  rw [h, δ.homogeneousPart_rep_pos_iff] at hg
  exact hg.symm

variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Faithful]
    (label : SimpleClass D → SimpleClass C) (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep)

theorem homogeneousPart_fpDim_pullback (g : G) (X : D) :
    fusionFPDim k (γ.homogeneousPart g (F.obj X)).obj =
      fusionFPDim k ((γ.pullback F label liftIso).homogeneousPart g X).obj :=
  γ.homogeneousPart_fpDim_map (γ.pullback F label liftIso) F
    (γ.component_obj_of_label F label liftIso) g X

end CatLib.FusionGrading
