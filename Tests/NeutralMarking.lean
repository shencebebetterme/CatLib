/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:14:18 +08:00
-/
import CatLib.FusionCategory.Grading.NeutralMarking

/-! # Marking a reconstructed category by the original neutral component

For a faithful grading `γ`, tag the objects of `C₁` by degree one.
After completing the homogeneous system to finite sums, this functor
still identifies `C₁` with the neutral component.
-/

noncomputable section
namespace Test.NeutralMarking
open CatLib CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C G) (hf : γ.IsFaithful)

private def ff : γ.neutralTags.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

omit [Finite G] in
private theorem exhaustive (X : γ.Homogeneous) (h : X.degree = 1) : γ.neutralTags.essImage X := by
  let Y : γ.Component 1 := ⟨X.obj, by rw [← h]; exact X.member⟩
  exact ⟨Y,⟨InducedCategory.isoMk (Iso.refl _)⟩⟩

private def marking : γ.Component 1 ≌ (γ.system hf).grading.Component 1 :=
  (γ.system hf).neutralEquivalence γ.neutralTags (ff γ) (fun _ => rfl) (exhaustive γ)

example : (marking γ hf).functor.Monoidal := by unfold marking; infer_instance

example : (marking γ hf).functor.Linear k := by
  let : γ.neutralTags.Additive := ⟨fun {_ _ _ _} => rfl⟩
  let : γ.neutralTags.Linear k := ⟨fun _ _ => rfl⟩
  unfold marking
  infer_instance

example : ((γ.system hf).neutralEquivalenceInclusion γ.neutralTags (ff γ)
    (fun _ => rfl) (exhaustive γ)).hom.IsMonoidal := inferInstance

#print axioms CatLib.HomogeneousSystem.neutralEquivalence
#print axioms CatLib.HomogeneousSystem.neutralLift_essSurj_iff
#print axioms CatLib.HomogeneousSystem.neutralEquivalenceInclusion

end Test.NeutralMarking
