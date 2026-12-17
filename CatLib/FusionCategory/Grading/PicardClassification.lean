/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:44:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.FusionCategory.Grading.PicardExtension
public import CatLib.FusionCategory.Grading.Classification

/-! # Classification by coherent presentations of bimodule products

A presentation includes chosen multiplication functors and natural
reassociations on the homogeneous union. A successful correction makes the
reassociations coherent. The equivalence criterion below compares the pieces
with their corrected tensorators over the prescribed neutral category.
Every faithful grading yields such data, and their realization recovers it.

See ENO, *Fusion categories and homotopy theory*, §§6–8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]

namespace PicardMultiplication.Presentation
variable {H K B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
  [Category.{u} H] [Preadditive H] [Linear k H]
  [Category.{u} K] [Preadditive K] [Linear k K]
  {A : TensorReassociation H} {D : A.GradedStructure k G}
  {A' : TensorReassociation K} {D' : A'.GradedStructure k G}
  {P P' : PicardMultiplication k G B}
  (F : P.Presentation D) (N : D.NeutralTensor B) (j : D.Correction)
  (F' : P'.Presentation D') (N' : D'.NeutralTensor B) (j' : D'.Correction)

/-- Corrected multiplication on the homogeneous pieces, before adding mixed sums. -/
abbrev pieces := (F.extensionData N).system j

/-- The marked neutral functor of the reconstructed extension. -/
abbrev marking : B ⥤ (F.pieces N j).Total :=
  (F.extensionData N).neutralFunctor j ⋙ (F.pieces N j).inclusion

/-- The corrected systems give equivalent extensions over `B` iff their
homogeneous pieces are related by a degree-preserving tensor equivalence
intertwining the two specified embeddings of `B`. -/
theorem classification :
    (∃ e : (F.pieces N j).grading.GradedEquivalence (F'.pieces N' j').grading,
      ∃ i : (F.extensionData N).neutralFunctor j ⋙ (F.pieces N j).inclusion ⋙
        e.equiv.functor ≅ F'.marking N' j', i.hom.IsMonoidal) ↔
    (∃ p : (F.pieces N j).Comparison (F'.pieces N' j'),
      ∃ i : (F.extensionData N).neutralFunctor j ⋙ p.equiv.functor ≅
        (F'.extensionData N').neutralFunctor j', i.hom.IsMonoidal) :=
  (F.pieces N j).gradedEquivalence_over_iff (F'.pieces N' j')
    ((F.extensionData N).neutralFunctor j) ((F'.extensionData N').neutralFunctor j')

end PicardMultiplication.Presentation

namespace FusionGrading
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C G) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory

/-- The multiplication data of a faithful grading need no scalar change. -/
def identityCorrection : (γ.homogeneousGrading hf).Correction :=
  ⟨1,(γ.pentagon_rescale_iff hf 1).mpr (by intro a b c d; simp)⟩

/-- The system obtained by applying reconstruction to the actual components.
The bimodule products supply the unit retracts through their universal property. -/
abbrev picardSystem :=
  (γ.picardPresentation hf).pieces (γ.twistData hf).toNeutralTensor (γ.identityCorrection hf)

/-- Forget the reconstructed degree tags to the original ambient category. -/
def picardInclusion : ((γ.picardPresentation hf).extensionData
    (γ.twistData hf).toNeutralTensor).Corrected (γ.identityCorrection hf) ⥤ C :=
  γ.homogeneousInclusion

instance : (γ.picardInclusion hf).Additive := inferInstanceAs γ.homogeneousInclusion.Additive
instance : (γ.picardInclusion hf).Linear k := inferInstanceAs (γ.homogeneousInclusion.Linear k)

instance : (γ.picardInclusion hf).Monoidal :=
  (coreMonoidalOfAssociativity (γ.picardInclusion hf) (Iso.refl _)
    (fun _ _ => Iso.refl _)
    (fun f g => (Category.comp_id ((γ.picardInclusion hf).map f ⊗ₘ
      (γ.picardInclusion hf).map g)).trans (Category.id_comp _).symm)
    (fun X Y Z => by
      let x := (γ.picardInclusion hf).obj X
      let y := (γ.picardInclusion hf).obj Y
      let z := (γ.picardInclusion hf).obj Z
      change 𝟙 (x ⊗ y) ▷ z ≫ 𝟙 _ ≫ γ.homogeneousInclusion.map
          ((1 : kˣ) • γ.homogeneousReassociation.α X Y Z) =
        (α_ x y z).hom ≫ x ◁ 𝟙 (y ⊗ z) ≫ 𝟙 _
      rw [one_smul, id_whiskerRight, Category.id_comp, Category.id_comp,
        whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl)).toMonoidal

/-- The original category realizes the presentation extracted from it. -/
def picardRealization : (γ.picardSystem hf).Realization γ where
  functor := γ.picardInclusion hf
  ff := γ.homogeneousGenerators.ff
  generate := γ.homogeneousGenerators.generate
  preserves X := X.member

/-- Every faithfully graded fusion category is graded tensor equivalent to
the extension reconstructed from its Brauer–Picard multiplication system. -/
def picardReconstruction : (γ.picardSystem hf).grading.GradedEquivalence γ :=
  (γ.picardRealization hf).extend

/-- The base of the corrected presentation is the original neutral subcategory. -/
abbrev picardNeutral := ((γ.picardPresentation hf).extensionData
  (γ.twistData hf).toNeutralTensor).neutralFunctor (γ.identityCorrection hf)

/-- Before adding sums the two neutral inclusions agree objectwise. -/
def picardBaseComparison :
    γ.picardNeutral hf ⋙ (γ.picardRealization hf).functor ≅
    γ.neutralTags ⋙ γ.homogeneousInclusion :=
  Iso.refl _

instance : (γ.picardBaseComparison hf).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
  rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
  rfl

/-- The graded equivalence back to `C` preserves the neutral marking as a
strong monoidal functor. -/
def picardReconstructionNeutral :
    γ.picardNeutral hf ⋙ (γ.picardSystem hf).inclusion ⋙
      (γ.picardReconstruction hf).equiv.functor ≅ γ.neutralTags ⋙ γ.homogeneousInclusion :=
  Functor.isoWhiskerLeft (γ.picardNeutral hf) (γ.picardRealization hf).restriction ≪≫
    γ.picardBaseComparison hf

instance : (γ.picardReconstructionNeutral hf).hom.IsMonoidal :=
  inferInstanceAs (Functor.whiskerLeft (γ.picardNeutral hf)
    (γ.picardRealization hf).restriction.hom ≫ (γ.picardBaseComparison hf).hom).IsMonoidal

end FusionGrading
end CatLib
