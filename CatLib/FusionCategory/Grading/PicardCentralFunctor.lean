/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:56:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCentralProducts
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.CategoryTheory.Monoidal.UnitComparison

/-! # The monoidal functor of central translations

The original action associators supply a tensorator into the regular
bimodule endofunctors, with functional composition. Invertibility of
translation by the unit supplies the unit constraint.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CompatibleReassociation
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P : PicardMultiplication k G C} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction) (b : P.NeutralCharge)
local notation "K" => corrected h j
local notation "E" => BimoduleFunctor (K) (K) (K) (K)

def actionFunctor : C ⥤ (E)ᴹᵒᵖ where
  obj X := mop (h.centralTranslation j b X)
  map f := (h.centralMap j b f).mop
  map_id X := by
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change (P.tag _).map ((𝟙 X) ⊵ₗ m.obj) = 𝟙 _
    rw [id_actionHomLeft]
    exact (P.tag _).map_id _
  map_comp {X Y Z} f g := by
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change (P.tag _).map ((f ≫ g) ⊵ₗ m.obj) = _
    rw [comp_actionHomLeft,Functor.map_comp]
    rfl

local notation "A" => actionFunctor h j b
def actionProduct (S T : C) : (A).obj S ⊗ (A).obj T ≅ (A).obj (S ⊗ T) :=
  (mopFunctor (E)).mapIso (h.centralProduct j b S T).symm

def actionUnit : 𝟙_ (E)ᴹᵒᵖ ≅ (A).obj (𝟙_ C) := by
  let U := h.centralTranslation j b (𝟙_ C)
  let e : P.translateLeft (𝟙_ C) ≅ 𝟭 P.Homogeneous :=
    NatIso.ofComponents (fun X => (P.tag _).mapIso (λₗ[C] X.obj)) (by
      intro X Y f
      induction f using OrthogonalSum.hom_induction with
      | zero X Y => simp
      | @single g x y f =>
        have a := congrArg (P.tag g).map (actionUnitIso_hom_naturality (C := C) f).symm
        rw [Functor.map_comp,Functor.map_comp] at a
        exact a)
  let : U.toFunctor.IsEquivalence := by
    rw [Functor.isEquivalence_iff_of_iso (show U.toFunctor ≅ 𝟭 (K) from e)]
    exact (CategoryTheory.Equivalence.refl).isEquivalence_functor
  have a : IsTensorInvertible U :=
    (BimoduleFunctor.invertible_iff_equivalence U).mpr ⟨U.asEquivalence,rfl⟩
  let := a.isEquivalence_tensorLeft
  let w : U ⊗ U ≅ U := (h.centralProduct j b _ _).symm ≪≫
    (unmopFunctor (E)).mapIso ((A).mapIso (λ_ (𝟙_ C)))
  exact (mopFunctor (E)).mapIso ((tensorLeft U).preimageIso ((ρ_ U) ≪≫ w.symm))

theorem action_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((A).map f ⊗ₘ (A).map g) ≫ (h.actionProduct j b X' Y').hom =
      (h.actionProduct j b X Y).hom ≫ (A).map (f ⊗ₘ g) := by
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  have r := actionAssocIso_inv_naturality f g (𝟙 m.obj)
  simp only [actionHom_id] at r
  have l : f ⊙ₗₘ (g ⊵ₗ m.obj) = X ⊴ₗ (g ⊵ₗ m.obj) ≫ f ⊵ₗ (Y' ⊙ₗ m.obj) := by
    rw [← id_actionHom,← actionHom_id f,← actionHom_comp,Category.id_comp,Category.comp_id]
  rw [l] at r
  have u := congrArg (P.tag _).map r
  simp only [Functor.map_comp] at u
  exact u

theorem action_assoc (X Y Z : C) :
    (h.actionProduct j b X Y).hom ▷ (A).obj Z ≫ (h.actionProduct j b (X ⊗ Y) Z).hom ≫
        (A).map (α_ X Y Z).hom =
      (α_ ((A).obj X) ((A).obj Y) ((A).obj Z)).hom ≫ (A).obj X ◁ (h.actionProduct j b Y Z).hom ≫
        (h.actionProduct j b X (Y ⊗ Z)).hom := by
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  have r : (αₗ X Y (Z ⊙ₗ m.obj)).inv ≫ (αₗ (X ⊗ Y) Z m.obj).inv ≫ (α_ X Y Z).hom ⊵ₗ m.obj =
      X ⊴ₗ (αₗ Y Z m.obj).inv ≫ (αₗ X (Y ⊗ Z) m.obj).inv := by
    apply (cancel_mono (αₗ X (Y ⊗ Z) m.obj).hom).mp
    apply (cancel_mono (X ⊴ₗ (αₗ Y Z m.obj).hom)).mp
    simp only [Category.assoc,associator_actionHom,Iso.inv_hom_id_assoc,Iso.inv_hom_id,
      Category.comp_id,← actionHomRight_comp,actionHomRight_id]
  have u := congrArg (P.tag _).map r
  simp only [Functor.map_comp] at u
  exact u.trans (Category.id_comp _).symm

instance : (h.actionFunctor j b).Monoidal :=
  (coreMonoidalOfAssociativity (A) (h.actionUnit j b) (h.actionProduct j b)
    (fun f g => h.action_natural j b f g) (h.action_assoc j b)).toMonoidal

/-- The tensor functor to the center associated to the prescribed comparisons. -/
def centerFunctor : C ⥤ Center (K) :=
  (A) ⋙ (BimoduleFunctor.regularCenterEquivalence (K)).inverse

instance : (h.centerFunctor j b).Monoidal := by unfold centerFunctor; infer_instance

end CatLib.PicardMultiplication.CompatibleReassociation
