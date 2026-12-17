/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:32:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionDescent
public import CatLib.FusionCategory.Sphericalization.CanonicalFusion
public import CatLib.TensorCategory.Sphericalization.SimpleSigns

/-! # Intrinsic categorical dimension of a faithfully graded fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] neutralFusionCategory CanonicalCover.fusion CanonicalCover.forgetMonoidal

variable {k G : Type*} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

/-- For a faithful grading the intrinsic categorical dimension is the order of the group
times the categorical dimension of its neutral component. This uses the two signed
simple lifts in the canonical sphericalization and applies to fusion categories without a specified pivotal structure. -/
theorem categoricalDim_eq_card_mul_neutral (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (γ.Component 1), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k) * categoricalDimOfIso k t := by
  let p := (exists_balanced_comparison (C := C) k).choose
  let D := CanonicalCover.Cover k C
  let F := SphericalCover.forget (canonicalFourthDual (C := C) k)
  let := SimpleClass.fintype k D
  let := CanonicalCover.fusion k C
  let : Abelian (SphericalCover (SphericalCover.fourthSquare p)) := (CanonicalCover.fusion k C).abelian
  let : (SphericalCover.forget (SphericalCover.fourthSquare p)).Additive := CanonicalCover.forgetAdditive k C
  let : (SphericalCover.forget (SphericalCover.fourthSquare p)).PreservesMonomorphisms := CanonicalCover.forgetPreservesMonomorphisms k C
  let e : Bool × SimpleClass C ≃ SimpleClass D := SphericalCover.Signs.signedSimpleEquiv k p
  let label (a : SimpleClass D) := (e.symm a).2
  have liftIso (a : SimpleClass D) : F.obj a.rep ≅ (label a).rep := by
    apply Classical.choice
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective a
    refine ⟨?_⟩
    simp only [label, e.symm_apply_apply]
    exact F.mapIso (SphericalCover.Signs.signedRepIso k p b i)
  exact γ.categoricalDim_of_pivotalCover F label liftIso e (fun _ _ => by simp [label])
    (by simpa using NeZero.ne (2 : k)) hf (CanonicalCover.pivotal (C := C) k) s t

end CatLib.FusionGrading
