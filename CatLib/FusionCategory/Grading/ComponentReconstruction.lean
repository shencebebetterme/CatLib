/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:15:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentReassociation
public import CatLib.FusionCategory.Grading.PicardObstruction

/-!
# Reconstruction from the extracted balanced products

The ambient associator provides the trivial correction. Forgetting the
degree labels gives a strong monoidal functor on the corrected pieces.
Extending it to finite sums recovers the original graded fusion category.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory
attribute [local instance] Abelian.hasFiniteBiproducts

local notation "sys" => γ.picardMultiplication hf
local notation "assoc" => γ.picardReassociation hf
local notation "h" => γ.picardReassociation_compatible hf
local notation "D" => PicardMultiplication.homogeneousGrading (sys) (assoc)

/-- The original balanced reassociation needs no scalar correction. -/
def componentCorrection : (D).Correction := by
  refine ⟨1, fun Z W X Y => ?_⟩
  simpa only [TensorReassociation.GradedStructure.rescale, Pi.one_apply, one_smul] using
    γ.picardPentagon hf Z W X Y

/-- The fourth obstruction of the actual universal product system vanishes.
This also applies if a different balanced reassociation was chosen to compute it. -/
theorem picard_obstruction₄_eq_zero :
    (sys).obstruction₄ (h).hasReassociation = 0 :=
  (PicardMultiplication.obstruction₄_eq_zero_iff_correction (h).hasReassociation (h)).mpr
    ⟨γ.componentCorrection hf⟩

variable [Finite G]
local notation "j" => γ.componentCorrection hf
local notation "dataN" => PicardMultiplication.Presentation.extensionData
  (PicardMultiplication.Presentation.rescale (PicardMultiplication.presentation (sys) (assoc))
    (Subtype.val (j))) (PicardMultiplication.CompatibleReassociation.neutralTensor (h) (j))

/-- The faithful functor back to `C` on the reconstructed homogeneous objects. -/
def componentEvaluation : (dataN).Corrected (j).afterRescale ⥤ C := γ.forgetPieces hf

instance : (γ.componentEvaluation hf).Additive := inferInstanceAs (γ.forgetPieces hf).Additive
instance : (γ.componentEvaluation hf).Linear k := inferInstanceAs ((γ.forgetPieces hf).Linear k)

local notation "ev" => γ.componentEvaluation hf
local notation "pieces" => PicardMultiplication.CompatibleReassociation.system (h) (j)

/-- Identify the image of the reconstructed unit using its action on
the degree-one copy of the original tensor unit. -/
def componentEvaluationUnit : 𝟙_ C ≅ (ev).obj (𝟙_ _) := by
  let X : (dataN).Corrected (j).afterRescale := ((sys).tag 1).obj (𝟙_ (γ.Component 1))
  exact ((ev).mapIso (λ_ X)).symm ≪≫ ρ_ ((ev).obj (𝟙_ _))

instance : (ev).Monoidal :=
  (coreMonoidalOfAssociativity (ev) (γ.componentEvaluationUnit hf)
    (fun _ _ => Iso.refl _)
    (fun f g => (Category.comp_id _).trans ((γ.forgetPieces_map hf f g).symm.trans
      (Category.id_comp _).symm))
    (fun X Y Z => by
      let x := (ev).obj X
      let y := (ev).obj Y
      let z := (ev).obj Z
      change 𝟙 (x ⊗ y) ▷ z ≫ 𝟙 _ ≫ (γ.forgetPieces hf).map
        ((1 : kˣ) • (1 : kˣ) • ((sys).comparisons (assoc)).reassociation.α X Y Z) =
          (α_ x y z).hom ≫ x ◁ 𝟙 (y ⊗ z) ≫ 𝟙 _
      rw [one_smul, one_smul, id_whiskerRight, Category.id_comp, Category.id_comp,
        whiskerLeft_id, Category.id_comp, Category.comp_id]
      exact γ.forgetPieces_associator hf X Y Z)).toMonoidal

/-- A realization on the orthogonal union. Every simple representative is
in the image with its specified degree. -/
def balancedRealization : (pieces).Realization γ where
  functor := ev
  ff := Functor.FullyFaithful.ofFullyFaithful (γ.forgetPieces hf)
  generate X := by
    obtain ⟨n,V,⟨e⟩⟩ := exists_rep_decomposition k X
    let f (i : Fin n) : γ.Component (γ.degree (V i)) :=
      ⟨(V i).rep,(γ.component_simple_rep _ (V i)).mpr rfl⟩
    exact ⟨n,fun i => ((sys).tag (γ.degree (V i))).obj (f i),⟨e.symm⟩⟩
  preserves X := X.obj.property

/-- Reconstructing from the universal products and balanced comparisons
of the grading gives a graded tensor equivalence back to `C`. -/
def balancedReconstruction : (pieces).grading.GradedEquivalence γ :=
  (γ.balancedRealization hf).extend

end CatLib.FusionGrading
