/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:34:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCoequalizer
public import CatLib.TensorCategory.Module.TensorByBimodule

/-! # Morita equivalence of internal algebras

Relative tensor products commute with module functors preserving
coequalizers. Apply this to a module equivalence and lift the regular
bimodule along its action on left algebra structures. Its image of the
other regular bimodule supplies the inverse. This proves the internal
algebra Morita criterion (EGNO, *Tensor Categories*, §§7.8 and 7.11).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {R S A B : Mon C}

namespace Bimodule
variable (F : RightModules A.X ⥤ RightModules B.X) [F.LeftLinear C]
  (L : Bimod R S) (N : Bimod S A)

theorem first_image : first L (image F N) ≫ μₗ F L.X (right N) =
    μₗ F (L.X ⊗ S.X) (right N) ≫ F.map (first L N) := μₗ_naturality_left F ..

theorem second_image : second L (image F N) ≫ μₗ F L.X (right N) =
    μₗ F (L.X ⊗ S.X) (right N) ≫ F.map (second L N) := by
  change ((αₗ L.X S.X (F.obj (right N))).hom ≫
    L.X ⊴ₗ (μₗ F S.X (right N) ≫ F.map γ[S.X,right N])) ≫ _ = _
  simp [second, Category.assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair F]

/-- The image of the balanced quotient composed with the lineator is
colimiting for the two actions on the image bimodule. -/
def imageCofork : Cofork (first L (image F N)) (second L (image F N)) :=
  Cofork.ofπ (μₗ F L.X (right N) ≫ F.map (quotient L N)) (by
    rw [← Category.assoc, first_image, Category.assoc, ← F.map_comp, balance,
      F.map_comp, ← Category.assoc, ← second_image, Category.assoc])

def imageCoforkIsColimit : IsColimit (imageCofork F L N) := by
  let h := isColimitCoforkMapOfIsColimit F (balance L N) (quotientIsColimit L N)
  refine Cofork.isColimitOfIsos _ h _ (μₗIso F (L.X ⊗ S.X) (right N)).symm
    (μₗIso F L.X (right N)).symm (Iso.refl _) ?_ ?_ ?_
  · exact (CommSq.vert_inv (g := μₗIso F _ _) (h := μₗIso F _ _) ⟨first_image F L N⟩).w.symm
  · exact (CommSq.vert_inv (g := μₗIso F _ _) (h := μₗIso F _ _) ⟨second_image F L N⟩).w.symm
  · simp [imageCofork]

def tensorImageRightIso :
    right (L.tensorBimod (image F N)) ≅ F.obj (right (L.tensorBimod N)) :=
  (quotientIsColimit L (image F N)).coconePointUniqueUpToIso (imageCoforkIsColimit F L N)

@[reassoc] theorem quotient_tensorImage :
    quotient L (image F N) ≫ (tensorImageRightIso F L N).hom =
    μₗ F L.X (right N) ≫ F.map (quotient L N) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (quotientIsColimit L (image F N))
    (imageCoforkIsColimit F L N) WalkingParallelPair.one

/-- A module functor preserving coequalizers carries relative tensor
products to relative tensor products, including both outer actions. -/
def tensorImageIso : L.tensorBimod (image F N) ≅ image F (L.tensorBimod N) :=
  isoOfRightIso (tensorImageRightIso F L N) (by
    apply (cancel_epi (R.X ⊴ₗ quotient L (image F N))).1
    change _ ≫ γ[R.X,right (L.tensorBimod (image F N))] ≫ (tensorImageRightIso F L N).hom =
      _ ≫ R.X ⊴ₗ (tensorImageRightIso F L N).hom ≫ μₗ F R.X (right (L.tensorBimod N)) ≫
        F.map γ[R.X,right (L.tensorBimod N)]
    rw [quotient_left_assoc, quotient_tensorImage, ← actionHomRight_comp_assoc, quotient_tensorImage,
      actionHomRight_comp, Category.assoc, μₗ_naturality_right_assoc, ← F.map_comp,
      quotient_left, F.map_comp, F.map_comp]
    change (αₗ R.X L.X (F.obj (right N))).inv ≫
      L.actLeft ⊵ₗ F.obj (right N) ≫ μₗ F L.X (right N) ≫ F.map (quotient L N) = _
    simp only [μₗ_naturality_left_assoc, μₗ_associativity_inv_assoc])

end Bimodule

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- Algebraic Morita equivalence is witnessed by two bimodules whose
two composites are isomorphic to the respective regular bimodules. -/
def AlgebraMoritaEquivalent (A B : Mon C) : Prop :=
  ∃ (P : Bimod A B) (Q : Bimod B A),
    Nonempty (P.tensorBimod Q ≅ Bimod.regular A) ∧ Nonempty (Q.tensorBimod P ≅ Bimod.regular B)

/-- Two internal algebras are Morita equivalent exactly when their right
module categories are equivalent as module categories over the ambient category. -/
theorem algebraMoritaEquivalent_iff (A B : Mon C) : AlgebraMoritaEquivalent A B ↔
    Nonempty (ModuleEquivalence C (RightModules A.X) (RightModules B.X)) := by
  constructor
  · rintro ⟨P, Q, ⟨u⟩, ⟨v⟩⟩
    exact ⟨moduleEquivalenceOfBimodules P Q u v⟩
  · rintro ⟨E⟩
    let F := E.toFunctor
    let P := Bimodule.image F (Bimod.regular A)
    obtain ⟨Q, e⟩ := Bimodule.preimage F (Bimod.regular B)
    refine ⟨P, Q, ⟨Bimodule.preimageIso F ((Bimodule.tensorImageIso F P Q).symm ≪≫
      Bicategory.whiskerLeftIso (a := A) (b := B) (c := B) P e ≪≫ Bimod.rightUnitorBimod P)⟩, ?_⟩
    exact ⟨Bimodule.tensorImageIso F Q (Bimod.regular A) ≪≫
      Bimodule.imageIso F (Bimod.rightUnitorBimod Q) ≪≫ e⟩

end CatLib
