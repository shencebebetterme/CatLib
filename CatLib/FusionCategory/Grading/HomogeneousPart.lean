/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:20:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DegreeProjector
public import CatLib.FusionCategory.SubcategoryProjection
public import CatLib.FusionCategory.Dimension.RegularHom
import CatLib.FusionCategory.Dimension.TensorFunctor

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
def homogeneousPart (g : G) (X : C) : SupportedPart (γ.component k C g) X :=
  SupportedPart.ofProjector (fun Y => IsMultifusionCategory.semisimple (k := k) Y)
    {i | γ.degree i = g} X

theorem homogeneousPart_fpDim (g : G) (X : C) :
    fusionFPDim k (γ.homogeneousPart g X).obj = ∑ i : SimpleClass C, if γ.degree i = g then
      (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep else 0 :=
  SupportedPart.fpDim_eq_sum (S := {i | γ.degree i = g}) (γ.homogeneousPart g X)

variable {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D G) (F : D ⥤ C) [F.Additive]
    (h : ∀ i : SimpleClass D, γ.component k C (δ.degree i) (F.obj i.rep))

/-- Any graded additive functor preserves the actual homogeneous parts,
naturally and compatibly with their inclusions. -/
def homogeneousPartIso (g : G) :
    SupportedPart.projection (δ.homogeneousPart g) ⋙ F ≅
      F ⋙ SupportedPart.projection (γ.homogeneousPart g) :=
  SupportedPart.projectionIso
    (fun X => IsMultifusionCategory.semisimple (k := l) X)
    (fun Y => IsMultifusionCategory.semisimple (k := k) Y)
    (S := {i | δ.degree i = g}) (T := {j | γ.degree j = g})
    F ((γ.degreeProjector_map_iff δ F).mpr h g) (δ.homogeneousPart g) (γ.homogeneousPart g)

@[reassoc (attr := simp)]
theorem homogeneousPartIso_hom_ι (g : G) (X : D) :
    (γ.homogeneousPartIso δ F h g).hom.app X ≫ (γ.homogeneousPart g (F.obj X)).ι =
      F.map (δ.homogeneousPart g X).ι :=
  SupportedPart.projectionIso_hom_app_ι (S := {i | δ.degree i = g}) (T := {j | γ.degree j = g})
    _ _ F _ _ _ _

include h in
/-- A graded tensor functor preserves the dimension in every degree. -/
theorem homogeneousPart_fpDim_map [F.Monoidal] (g : G) (X : D) :
    fusionFPDim k (γ.homogeneousPart g (F.obj X)).obj =
      fusionFPDim l (δ.homogeneousPart g X).obj :=
  (fusionFPDim_iso k ((γ.homogeneousPartIso δ F h g).app X).symm).trans
    (fusionFPDim_monoidal_between l k F _)

end FusionGrading
end CatLib
