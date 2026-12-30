/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:20:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BimoduleProjector
public import CatLib.FusionCategory.SubcategoryProjection
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Maximal homogeneous subobjects

A homogeneous part represents maps from the corresponding component.
Its FP dimension is the sum of the multiplicities of the supported
simple objects times their dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The universal property of a supported subobject is linear. -/
def SupportedPart.homLinearEquiv (K : Type*) [Field K] {B : Type*} [Category* B]
    [Preadditive B] [Linear K B] {P : ObjectProperty B} {A X : B}
    (p : SupportedPart P X) (h : P A) :
    (A ⟶ p.obj) ≃ₗ[K] (A ⟶ X) where
  toFun f := f ≫ p.ι
  invFun := p.lift h
  left_inv _ := (cancel_mono p.ι).mp (p.lift_ι h _)
  right_inv := p.lift_ι h
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

omit [IsAlgClosed k] in
theorem SupportedPart.simpleMultiplicity {S : Set (SimpleClass C)} {X : C}
    (p : SupportedPart (simpleSupport S) X) (i : SimpleClass C) :
    Module.finrank k (i.rep ⟶ p.obj) =
      if i ∈ S then Module.finrank k (i.rep ⟶ X) else 0 := by
  split
  next h => exact (p.homLinearEquiv k ((simpleSupport.rep_iff S i).mpr h)).finrank_eq
  next h =>
    exact Nat.eq_zero_of_not_pos fun n => h (p.supported i
      (Module.finrank_pos_iff_exists_ne_zero.mp n))

variable [Fintype (SimpleClass C)]

theorem SupportedPart.fpDim_eq_sum {S : Set (SimpleClass C)} {X : C}
    (p : SupportedPart (simpleSupport S) X) :
    fusionFPDim k p.obj = ∑ i : SimpleClass C, if i ∈ S then
      (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep else 0 := by
  rw [fusionFPDim_sum_simples]
  apply Finset.sum_congr rfl
  intro i _
  rw [p.simpleMultiplicity (k := k)]
  split <;> simp

namespace FusionGrading
variable {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- The image of the natural projection onto degree `g`. -/
def homogeneousPart (g : G) (X : C) : SupportedPart (γ.component k C g) X := by
  let e : X ⟶ X := (γ.degreeProjector g).app X
  have fixed : image.ι e ≫ e = image.ι e := by
    apply (cancel_epi (factorThruImage e)).mp
    rw [← Category.assoc,image.fac]
    exact NatTrans.congr_app (simpleSupportProjector_idempotent (k := k)
      (fun i => γ.degree i = g)) X
  refine ⟨image e,?_,image.ι e,inferInstance,?_⟩
  · rintro i ⟨f,hf⟩
    by_contra h
    apply hf
    apply (cancel_mono (image.ι e)).mp
    rw [zero_comp,← fixed,← Category.assoc]
    exact (comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) i
      (f ≫ image.ι e)).trans (ite_eq_right h)
  · intro A h f
    refine ⟨f ≫ factorThruImage e,?_⟩
    rw [Category.assoc,image.fac]
    change f ≫ (γ.degreeProjector g).app X = _
    refine ((γ.degreeProjector g).naturality f).trans ?_
    rw [γ.degreeProjector_of_component h]
    simp

theorem homogeneousPart_fpDim (g : G) (X : C) :
    fusionFPDim k (γ.homogeneousPart g X).obj = ∑ i : SimpleClass C, if γ.degree i = g then
      (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep else 0 :=
  SupportedPart.fpDim_eq_sum (S := {i | γ.degree i = g}) (γ.homogeneousPart g X)

end FusionGrading
end CatLib
