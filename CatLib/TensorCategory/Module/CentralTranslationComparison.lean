/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:33:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.CentralFamilies

/-!
# Comparing the two central actions on a bimodule

Write the right action as a left action of `Dᴹᵒᵖ`. An identification
`Z · m ≅ m · F(Z)` of central translations must intertwine both actions,
and multiplication of central objects. Such identifications pull back along
fully faithful bimodule functors.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (M : Type*) [Category* M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] (F : Center C ⥤ Center Dᴹᵒᵖ) [F.Monoidal]

/-- Sliding `Z` through an object of the bimodule: `Z · m ≅ m · F(Z)`.
Both action equations include the interchange of the given bimodule. -/
structure CentralTranslationComparison where
  iso (Z : Center C) (m : M) : Z.1 ⊙ₗ m ≅ (F.obj Z).1 ⊙ₗ m
  naturality (Z : Center C) {m n : M} (f : m ⟶ n) :
    Z.1 ⊴ₗ f ≫ (iso Z n).hom = (iso Z m).hom ≫ (F.obj Z).1 ⊴ₗ f
  naturality_center {Z W : Center C} (f : Z ⟶ W) (m : M) :
    f.f ⊵ₗ m ≫ (iso W m).hom = (iso Z m).hom ≫ (F.map f).f ⊵ₗ m
  left (Z : Center C) (X : C) (m : M) :
    (iso Z (X ⊙ₗ m)).hom = (centralActionIso Z X m).hom ≫ X ⊴ₗ (iso Z m).hom ≫
      μₗ (MonoidalRightAction.actionRight M (F.obj Z).1.unmop) X m
  right (Z : Center C) (Y : Dᴹᵒᵖ) (m : M) :
    (iso Z (Y ⊙ₗ m)).hom ≫ (centralActionIso (F.obj Z) Y m).hom =
      μₗ (MonoidalRightAction.actionRight M Y.unmop) Z.1 m ≫ Y ⊴ₗ (iso Z m).hom
  tensor (Z W : Center C) (m : M) :
    (αₗ Z.1 W.1 m).inv ≫ (iso (Z ⊗ W) m).hom =
      Z.1 ⊴ₗ (iso W m).hom ≫ (iso Z ((F.obj W).1 ⊙ₗ m)).hom ≫
        (αₗ (F.obj Z).1 (F.obj W).1 m).inv ≫ (μ F Z W).f ⊵ₗ m

namespace CentralTranslationComparison
attribute [reassoc] naturality naturality_center right tensor
variable {M F} {N : Type*} [Category* N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
    [BimoduleCategory C D N] (T : BimoduleFunctor C D M N)
    (ff : T.toFunctor.FullyFaithful) (e : CentralTranslationComparison N F)
local notation "J" => T.toFunctor

/-- The unique comparison lifting the conjugated comparison on `T(m)`. -/
def pullIso (Z : Center C) (m : M) : Z.1 ⊙ₗ m ≅ (F.obj Z).1 ⊙ₗ m :=
  ff.preimageIso ((μₗIso J Z.1 m).symm ≪≫ e.iso Z ((J).obj m) ≪≫ μₗIso J (F.obj Z).1 m)

@[reassoc] theorem pullIso_map (Z : Center C) (m : M) :
    μₗ J Z.1 m ≫ (J).map (e.pullIso T ff Z m).hom =
      (e.iso Z ((J).obj m)).hom ≫ μₗ J (F.obj Z).1 m := by
  unfold pullIso
  rw [Functor.FullyFaithful.preimageIso_hom, ff.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_hom]
  exact (μₗIso J Z.1 m).hom_inv_id_assoc _

@[reassoc] theorem pullIso_naturality (Z : Center C) {m n : M} (f : m ⟶ n) :
    Z.1 ⊴ₗ f ≫ (e.pullIso T ff Z n).hom = (e.pullIso T ff Z m).hom ≫ (F.obj Z).1 ⊴ₗ f := by
  apply ff.map_injective
  apply (cancel_epi (μₗ J Z.1 m)).mp
  rw [Functor.map_comp, Functor.map_comp, ← μₗ_naturality_right_assoc, pullIso_map,
    e.naturality_assoc, pullIso_map_assoc, μₗ_naturality_right]

theorem pullIso_naturality_center {Z W : Center C} (f : Z ⟶ W) (m : M) :
    f.f ⊵ₗ m ≫ (e.pullIso T ff W m).hom =
      (e.pullIso T ff Z m).hom ≫ (F.map f).f ⊵ₗ m := by
  apply ff.map_injective
  apply (cancel_epi (μₗ J Z.1 m)).mp
  rw [Functor.map_comp, Functor.map_comp, ← μₗ_naturality_left_assoc, pullIso_map,
    e.naturality_center_assoc, pullIso_map_assoc, μₗ_naturality_left]

theorem pullIso_left (Z : Center C) (X : C) (m : M) :
    (e.pullIso T ff Z (X ⊙ₗ m)).hom = (centralActionIso Z X m).hom ≫
      X ⊴ₗ (e.pullIso T ff Z m).hom ≫ μₗ (MonoidalRightAction.actionRight M (F.obj Z).1.unmop) X m := by
  apply ff.map_injective
  apply (cancel_epi (μₗ J Z.1 (X ⊙ₗ m))).mp
  apply (cancel_epi (Z.1 ⊴ₗ μₗ J X m)).mp
  rw [pullIso_map, e.naturality_assoc, e.left, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  erw [← centralActionIso_lineator_assoc, ← μₗ_naturality_right_assoc,
    ← actionHomRight_comp_assoc, pullIso_map, actionHomRight_comp, Category.assoc]
  have w := T.interchange X m (F.obj Z).1.unmop
  erw [w]
  simp only [centralActionIso, Iso.trans_hom, Category.assoc]
  rfl

theorem pullIso_right (Z : Center C) (Y : Dᴹᵒᵖ) (m : M) :
    (e.pullIso T ff Z (Y ⊙ₗ m)).hom ≫ (centralActionIso (F.obj Z) Y m).hom =
      μₗ (MonoidalRightAction.actionRight M Y.unmop) Z.1 m ≫ Y ⊴ₗ (e.pullIso T ff Z m).hom := by
  apply ff.map_injective
  apply (cancel_epi (μₗ J Z.1 (Y ⊙ₗ m))).mp
  apply (cancel_epi (Z.1 ⊴ₗ μₗ J Y m)).mp
  rw [Functor.map_comp, Functor.map_comp, pullIso_map_assoc]
  have w := T.interchange Z.1 m Y.unmop
  erw [e.naturality_assoc, ← centralActionIso_lineator, e.right_assoc,
    ← reassoc_of% w, ← μₗ_naturality_right]
  have eq := congrArg (fun f => Y ⊴ₗ f) (e.pullIso_map T ff Z m)
  simp only [actionHomRight_comp] at eq
  erw [reassoc_of% eq]

theorem pullIso_tensor (Z W : Center C) (m : M) :
    (αₗ Z.1 W.1 m).inv ≫ (e.pullIso T ff (Z ⊗ W) m).hom =
      Z.1 ⊴ₗ (e.pullIso T ff W m).hom ≫ (e.pullIso T ff Z ((F.obj W).1 ⊙ₗ m)).hom ≫
        (αₗ (F.obj Z).1 (F.obj W).1 m).inv ≫ (μ F Z W).f ⊵ₗ m := by
  apply ff.map_injective
  apply (cancel_epi (μₗ J Z.1 (W.1 ⊙ₗ m))).mp
  apply (cancel_epi (Z.1 ⊴ₗ μₗ J W.1 m)).mp
  simp only [Functor.map_comp]
  erw [μₗ_associativity_inv_assoc, e.pullIso_map T ff (Z ⊗ W) m, e.tensor_assoc, ← μₗ_naturality_right_assoc,
    ← actionHomRight_comp_assoc, pullIso_map, actionHomRight_comp, Category.assoc, pullIso_map_assoc,
    e.naturality_assoc Z (μₗ J (F.obj W).1 m), μₗ_associativity_inv_assoc,
    μₗ_naturality_left]
  rfl

/-- Pull back an identification of central translations along a fully faithful
bimodule functor `T`, by lifting through the two lineators of `T`. -/
def pull : CentralTranslationComparison M F where
  iso := e.pullIso T ff
  naturality Z {_ _} f := e.pullIso_naturality T ff Z f
  naturality_center f m := e.pullIso_naturality_center T ff f m
  left := e.pullIso_left T ff
  right := e.pullIso_right T ff
  tensor := e.pullIso_tensor T ff

end CentralTranslationComparison
end CatLib
