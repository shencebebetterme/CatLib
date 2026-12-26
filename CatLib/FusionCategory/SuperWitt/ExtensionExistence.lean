/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:07:03 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.Dimension.Intrinsic
import CatLib.FusionCategory.Witt.Product
import CatLib.QuantumTopology.GlobalDimension
import CatLib.QuantumTopology.MinimalExtension
import CatLib.FusionCategory.ModularExtension.MinimalClasses.Existence

/-! # Minimal nondegenerate extensions and surjectivity onto the super-Witt group

Apply the charged component construction of quantum-topology R1455 to
the given braided category. The construction supplies both centralizer
identities. The first gives the FP dimension by the nondegenerate
centralizer formula. The intrinsic dimension follows separately from the
squared norms in the construction, without a positivity assumption.

Reference: Johnson-Freyd and Reutter, *Minimal nondegenerate extensions*.
-/

public section
namespace CatLib
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v u

/-- Johnson-Freyd–Reutter over the complex numbers. The extension has the
same object and hom universes, and uses the specified embedding of sVec. -/
theorem SuperCenter.exists_minimalExtension {C : Type u} [Category.{v} C]
    [BraidedFusionCategory ℂ C] (s : SuperCenter ℂ C) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D)
      (i : LinearBraidedEmbedding ℂ C D),
      IsMugerNondegenerate D ∧
      (∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W) ∧
      (∀ W, (s.F ⋙ i.F).essImage W ↔ ∀ V, Centralizes (i.F.obj V) W) ∧
      fusionGlobalFPDim (C := D) ℂ = 2 * fusionGlobalFPDim (C := C) ℂ ∧
      FusionCategory.intrinsicDim ℂ D = 2 * FusionCategory.intrinsicDim ℂ C := by
  let := AdmitsFusion.ofExisting ℂ C
  have h := (QuantumTopology.slightlyDegenerate_iff (C := C)).mpr ⟨s⟩
  obtain ⟨D,cat,add,lin,mon,br,rr,fd,F,b,t,_,_,m,_,c,_,d⟩ :=
    CatLib.TensorCategory.exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate_proved h
  obtain ⟨r⟩ := CatLib.AdmitsMultitensor.hasDuals (k := ℂ) (C := D)
  let : RigidCategory D := { r with toRightRigidCategory := rr }
  let := AdmitsFusion.withDuals ℂ D
  let := BraidedFusionCategory.ofExisting ℂ D
  have nd : IsMugerNondegenerate D := CatLib.hasTrivialMugerCenter_iff_isMugerNondegenerate.mp t
  let := m.full
  let := m.faithful
  let i : LinearBraidedEmbedding ℂ C D :=
    { F := F, additive := m.additive, linear := m.linear, braided := b,
      ff := Functor.FullyFaithful.ofFullyFaithful F }
  have minimal := (QuantumTopology.minimal_iff s i nd).mp m
  refine ⟨D,cat,inferInstance,i,nd,minimal,QuantumTopology.centralizerImage s i c,
    ((s.minimal_iff_fpDim i nd).mp minimal).symm, ?_⟩
  rw [← QuantumTopology.globalDim, ← QuantumTopology.globalDim]
  exact d

namespace SuperWitt

/-- A model in the ordinary Witt group extending the chosen super-Witt model. -/
theorem Model.exists_minimalExtension (B : Model ℂ) :
    ∃ (U : Witt.Model ℂ) (i : LinearBraidedEmbedding ℂ B.C U.C),
      IsMinimalExtension B U i ∧
      fusionGlobalFPDim (C := U.C) ℂ = 2 * fusionGlobalFPDim (C := B.C) ℂ ∧
      FusionCategory.intrinsicDim ℂ U.C = 2 * FusionCategory.intrinsicDim ℂ B.C := by
  obtain ⟨D,cat,fus,i,nd,h,_,f,d⟩ := B.base.exists_minimalExtension
  exact ⟨⟨D,nd⟩,i,h,f,d⟩

/-- Each generator lifts through the standard scalar-extension map. -/
theorem Model.exists_lift (B : Model ℂ) :
    ∃ U : Witt.Model ℂ, baseChange ℂ (Witt.classOf U) = classOf B := by
  obtain ⟨U,i,h,_⟩ := B.exists_minimalExtension
  exact ⟨U,baseChange_of_minimalExtension i h⟩

/-- The base-change map from the Witt group of nondegenerate braided fusion
categories to the super-Witt group is surjective over ℂ. -/
theorem baseChange_surjective : Function.Surjective (baseChange ℂ) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (relations ℂ) x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | of X =>
    obtain ⟨U,h⟩ := X.exists_lift
    exact ⟨Witt.classOf U,h⟩
  | neg X _ =>
    obtain ⟨U,h⟩ := X.exists_lift
    exact ⟨-Witt.classOf U, by rw [map_neg, h, map_neg]; rfl⟩
  | add a b i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨p+q, by rw [map_add,hp,hq,map_add]⟩

/-- Every element of the presented super-Witt group is represented by a
single slightly degenerate category. It can even be taken split. -/
theorem exists_split_representative (x : SuperWittGroup ℂ) :
    ∃ U : Witt.Model ℂ, classOf U.tensorSVec = x := by
  obtain ⟨a,rfl⟩ := baseChange_surjective x
  obtain ⟨U,rfl⟩ := Witt.classOf_surjective a
  exact ⟨U,(baseChange_classOf U).symm⟩

theorem classOf_surjective : Function.Surjective (classOf (k := ℂ)) := by
  intro x
  obtain ⟨U,h⟩ := exists_split_representative x
  exact ⟨U.tensorSVec,h⟩

end SuperWitt
end CatLib
