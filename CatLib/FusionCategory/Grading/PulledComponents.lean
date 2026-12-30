/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:50:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Pullback
public import CatLib.FusionCategory.Grading.HomogeneousPart
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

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

variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Monoidal] [F.Additive] [F.Faithful]
    (label : SimpleClass D → SimpleClass C) (liftIso : ∀ i : SimpleClass D, F.obj i.rep ≅ (label i).rep)

theorem homogeneousPart_fpDim_pullback (g : G) (X : D) :
    fusionFPDim k (γ.homogeneousPart g (F.obj X)).obj =
      fusionFPDim k ((γ.pullback F label liftIso).homogeneousPart g X).obj := by
  rw [γ.homogeneousPart_fpDim,← Finset.sum_filter]
  simp_rw [fun x : SimpleClass C => hom_finrank_image k F x.rep X,
    Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm,(γ.pullback F label liftIso).homogeneousPart_fpDim]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a (x : SimpleClass C) : Module.finrank k (x.rep ⟶ F.obj i.rep) =
      if x = label i then 1 else 0 := by
    rw [(Linear.homCongr k (Iso.refl _) (liftIso i)).finrank_eq,simpleClass_hom_finrank]
  have d : fusionFPDim k (label i).rep = fusionFPDim k i.rep :=
    (fusionFPDim_iso k (liftIso i).symm).trans
      (fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
        (Functor.Monoidal.εIso F).symm _)
  simp [a,mul_ite,ite_mul,pullback,d]

end CatLib.FusionGrading
