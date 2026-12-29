/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:48 +08:00
-/
module

public import CatLib.Models.RankFour.AdjointE8.Multiplication
public import CatLib.Models.SlTwo.E8Extension
public import CatLib.FusionCategory.Grothendieck.InductionProducts
public import CatLib.TensorCategory.Condensation.Fusion

/-! # The eight simple modules of the E₈ algebra

The Gram factor determines the multiplicities of the free modules up to
permuting the simple modules. The monoidal free functor then computes the
relative tensor products for the four even labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open SlTwo SlTwo.SU2 SlTwo.SU2.E8
open CategoryTheory MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

/-- The ambient category, including nonlocal modules. -/
abbrev Modules := RightModules algebra.X

@[instance_reducible] def moduleFusion : FusionCategory ℂ Modules :=
  RightModules.fusion ℂ algebra.X etale

theorem comm : IsCommMonObj algebra.X := etale.1.1
attribute [local instance] comm moduleFusion Abelian.hasFiniteBiproducts
@[instance_reducible] def moduleRigid : RigidCategory Modules := moduleFusion.rigid
attribute [local instance] moduleRigid
theorem modulePreadditive : MonoidalPreadditive Modules := moduleFusion.monoidalPreadditive
attribute [local instance] modulePreadditive

theorem has_numbering :
    ∃ e : Fin 8 ≃ SimpleClass Modules, ∀ i j, inductionMatrix algebra.X i (e j) = e8Induction i j := by
  let := SimpleClass.fintype ℂ Modules
  have g : inductionMatrix algebra.X * (inductionMatrix algebra.X)ᵀ =
      e8Induction * e8Inductionᵀ :=
    Matrix.ext fun i j =>
      (induction_gram_support algebra.X etale.1.2 mult i j).trans (e8_gram i j).symm
  exact IntegralGram.equiv _ e8Induction e8Sections g e8Sections_left
    (inductionMatrix_dom algebra.X) (fun _ _ => Int.natCast_nonneg _) (fun w i => induction_nonneg i w)

/-- Index all simples by the eight columns of the E₈ induction matrix. -/
def numbering : Fin 8 ≃ SimpleClass Modules := has_numbering.choose

theorem induced (i : Weight 28) (j : Fin 8) :
    inductionMatrix algebra.X i (numbering j) = e8Induction i j :=
  has_numbering.choose_spec i j

/-- The vacuum gives the regular right module. -/
theorem numbering_zero : numbering 0 = fusionUnitClass ℂ := by
  have h := induced 0 0
  change (Module.finrank ℂ ((rightModuleMonad algebra.X).free.obj (𝟙_ (SU2 28)) ⟶
    (numbering 0).rep) : ℤ) = 1 at h
  have iso : (rightModuleMonad algebra.X).free.obj (𝟙_ (SU2 28)) ≅
      (fusionUnitClass (C := Modules) ℂ).rep :=
    RightModules.freeTensorUnitIso algebra.X ≪≫ (fusionUnitClassRepIso ℂ).symm
  rw [(Linear.homCongr ℂ iso (Iso.refl _)).finrank_eq,simpleClass_hom_finrank] at h
  split at h
  · exact Eq.symm ‹_›
  · norm_num at h

/-- Multiplying arbitrary free modules in the column basis. -/
theorem free_products (x y : Weight 28) (l : Fin 8) :
    (∑ i, e8Induction x i * ∑ j, e8Induction y j *
      (categoryTable ℂ numbering i j l : ℤ)) =
    ∑ w : Weight 28, (fusion 28 x y w : ℤ) * e8Induction w l := by
  have eq := tensorFunctor_induction_products ℂ (rightModuleMonad algebra.X).free (line 28)
    (labels 28) (fun i => SimpleClass.repOfIso (line 28 i)) numbering e8Induction induced x y l
  simpa only [categoryTable,fusionMultiplicity,multiplicity] using eq

/-- Products of two even vertices, with all eight possible outputs. -/
theorem even_products (i j : Fin 4) (l : Fin 8) :
    (categoryTable ℂ numbering (vertex i) (vertex j) l : ℤ) = expanded l i j :=
  products_of_induction l (fun a b => (categoryTable ℂ numbering a b l : ℤ))
    (fun a b => free_products (freeWeight a) (freeWeight b) l) i j

end CatLib.RankFour.AdjointE8
