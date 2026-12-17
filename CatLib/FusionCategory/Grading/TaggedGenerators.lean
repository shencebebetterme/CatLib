/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:57:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HomogeneousEnvelope
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.CategoryTheory.Semisimple.Deligne

/-! # Generators and duality in a tagged fusion grading

For a grading `C = ⨁ g, C_g`, the full category of homogeneous objects
retains each degree tag. Its Schur generators are the tagged simple objects
of `C`. Both duals invert degrees, and each nonempty component supplies a
splitting of the unit through a product in inverse degrees.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§6 on extensions by a finite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory CategoryTheory.Limits MonoidalCategory DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u

section
variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- The neutral tag of `𝟙` keeps the scalar endomorphisms of the ambient tensor unit. -/
theorem taggedUnitScalars : Function.Bijective (algebraMap k (End (𝟙_ γ.Homogeneous))) :=
  (bijective_algebraMap_end_map_iff k γ.homogeneousInclusion
    (fullyFaithfulInducedFunctor _) _).mp (IsTensorCategory.unit_scalars (k := k) (C := C))

/-- Rigidity of the homogeneous objects. The left and right duals retain
the ambient duality pairings and receive the inverse degree tag. -/
instance taggedRigid : RigidCategory γ.Homogeneous where
  rightDual X := {
    rightDual := ⟨X.degree⁻¹, X.objᘁ, γ.rightDual_support X.member⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ γ.homogeneousInclusion _ _ _
      X ⟨X.degree⁻¹, X.objᘁ, γ.rightDual_support X.member⟩ (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨X.degree⁻¹, ᘁX.obj, γ.leftDual_support X.member⟩
    exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ γ.homogeneousInclusion _ _ _
      ⟨X.degree⁻¹, ᘁX.obj, γ.leftDual_support X.member⟩ X (LeftRigidCategory.leftDual X.obj).exact }

@[simp] theorem taggedRightDual_degree (X : γ.Homogeneous) :
    (Xᘁ : γ.Homogeneous).degree = X.degree⁻¹ := rfl

@[simp] theorem taggedLeftDual_degree (X : γ.Homogeneous) :
    (ᘁX : γ.Homogeneous).degree = X.degree⁻¹ := rfl

@[simp] theorem taggedRightDual_obj (X : γ.Homogeneous) :
    (Xᘁ : γ.Homogeneous).obj = (X.objᘁ : C) := rfl

@[simp] theorem taggedLeftDual_obj (X : γ.Homogeneous) :
    (ᘁX : γ.Homogeneous).obj = (ᘁX.obj : C) := rfl

/-- A nonzero homogeneous object splits the unit through `X ⊗ Xᘁ` by its
coevaluation. The retraction is chosen in the semisimple ambient category. -/
def taggedUnitRetract (X : γ.Homogeneous) (nz : 𝟙 X ≠ 0) :
    Retract (𝟙_ γ.Homogeneous) (X ⊗ Xᘁ) := by
  have h : 𝟙 X.obj ≠ 0 := fun e => nz (InducedCategory.hom_ext e)
  let := FusionCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi X.obj (X.objᘁ : C) h).1
  let := FusionCategory.projective k (𝟙_ C)
  let := injective_of_projective (𝟙_ C)
  let i := η_ X.obj (X.objᘁ : C)
  let p : Retract (𝟙_ C) (X.obj ⊗ X.objᘁ) :=
    ⟨i, Injective.factorThru (𝟙 _) i, Injective.comp_factorThru ..⟩
  exact ⟨InducedCategory.homMk p.i, InducedCategory.homMk p.r,
    InducedCategory.hom_ext p.retract⟩

/-- In a faithful grading, each degree `g` admits objects `B ∈ C_{g⁻¹}`,
`U ∈ C_g` with `𝟙` a retract of `B ⊗ U`. -/
theorem taggedCover (hf : γ.IsFaithful) (g : G) :
    ∃ B U : γ.Homogeneous, B.degree = g⁻¹ ∧ U.degree = g ∧
      Nonempty (Retract (𝟙_ γ.Homogeneous) (B ⊗ U)) := by
  obtain ⟨B, hB, nz⟩ := (γ.homogeneousGrading hf).nonempty g⁻¹
  change B.degree = g⁻¹ at hB
  exact ⟨B, Bᘁ, hB, by simp [hB], ⟨γ.taggedUnitRetract B nz⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G)

/-- Lift all ambient simple representatives to their own degree tags. The
matrix coefficients of their decompositions generate every tagged identity. -/
def taggedGenerators : SchurGenerators k (simpleLabels.{u} C) γ.Homogeneous :=
  SchurGenerators.ofFullyFaithful k γ.homogeneousInclusion (fullyFaithfulInducedFunctor _)
    (γ.tagSimple ∘ labelEquiv k C) (labelEquiv k C) (fun _ => Iso.refl _)
    (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple (k := k))

/-- The degree assigned to a tagged generator is the original grading on its simple class. -/
theorem taggedDegree (i : simpleLabels.{u} C) :
    (γ.taggedGenerators.obj i).degree = γ.degree (labelEquiv k C i) := rfl

/-- Faithfulness is equivalent to meeting every degree among the Schur generators. -/
theorem taggedDegree_surjective_iff :
    Function.Surjective (fun i => (γ.taggedGenerators.obj i).degree) ↔ γ.IsFaithful := by
  constructor
  · intro h g
    obtain ⟨i,hi⟩ := h g
    exact ⟨labelEquiv k C i, hi⟩
  · intro hf
    change Function.Surjective (γ.degree ∘ labelEquiv k C)
    exact Function.Surjective.comp hf (labelEquiv k C).surjective

/-- Every component of a faithful grading contains a tagged generator. -/
theorem taggedDegree_surjective (hf : γ.IsFaithful) :
    Function.Surjective (fun i => (γ.taggedGenerators.obj i).degree) :=
  γ.taggedDegree_surjective_iff.mpr hf

end CatLib.FusionGrading
