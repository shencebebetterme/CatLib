/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TwoCategory.Resolution
public import CatLib.TwoCategory.Sums.OfResolution

/-! # Functoriality of finite bicategorical direct sums

An additive pseudofunctor carries the resolution of an identity to a
resolution of the new identity. In the other direction a local equivalence
lifts enough of the product property to construct a direct sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B C : Type*} [Bicategory B] [Bicategory C] {J : Type*} [Fintype J]
  {D : J → B} {P : B}

section Map

variable [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : C, Preadditive (X ⟶ Y)]
  [LocallyAdditive C] [∀ X Y : C, HasFiniteBiproducts (X ⟶ Y)]

/-- Transport an orthogonal resolution of the identity to a locally
additive bicategory. The source need not have biproducts. -/
def DirectSum.mapResolution (F : B ⥤ᵖ C) (hF : ∀ X Y, (F.mapFunctor X Y).Additive)
    (π : ∀ i, P ⟶ D i) (ι₀ : ∀ i, D i ⟶ P)
    (diag : ∀ i, ι₀ i ≫ π i ≅ 𝟙 (D i)) (off : ∀ i j, i ≠ j → IsZero (ι₀ i ≫ π j))
    (s : ∀ i, 𝟙 P ⟶ π i ≫ ι₀ i) (r : ∀ i, π i ≫ ι₀ i ⟶ 𝟙 P)
    (total : ∑ i, s i ≫ r i = 𝟙 (𝟙 P)) : DirectSum (fun i => F.obj (D i)) (F.obj P) := by
  refine DirectSum.ofResolution (fun i => F.map (π i)) (fun i => F.map (ι₀ i))
    (fun i => (F.mapComp _ _).symm ≪≫ F.map₂Iso (diag i) ≪≫ F.mapId _)
    (fun i j h => ((F.mapFunctor _ _).map_isZero (off i j h)).of_iso (F.mapComp _ _).symm)
    (fun i => (F.mapId _).inv ≫ F.map₂ (s i) ≫ (F.mapComp _ _).hom)
    (fun i => (F.mapComp _ _).inv ≫ F.map₂ (r i) ≫ (F.mapId _).hom) ?_
  have e (i : J) : ((F.mapId P).inv ≫ F.map₂ (s i) ≫ (F.mapComp _ _).hom) ≫
      ((F.mapComp _ _).inv ≫ F.map₂ (r i) ≫ (F.mapId P).hom) =
      (F.mapId P).inv ≫ (F.mapFunctor P P).map (s i ≫ r i) ≫ (F.mapId P).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (_ ≫ ·) (F.map₂_comp_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => e i, ← Preadditive.comp_sum]
  refine (congrArg (_ ≫ ·) ((Preadditive.sum_comp _ _ _).symm.trans (congrArg (· ≫ _)
    (((F.mapFunctor P P).map_sum _ _).symm.trans
      ((congrArg _ total).trans ((F.mapFunctor P P).map_id _)))))).trans ?_
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _)

/-- Additive pseudofunctors preserve finite direct sums. -/
def DirectSum.map [LocallyAdditive B] (S : DirectSum D P) (F : B ⥤ᵖ C)
    (hF : ∀ X Y, (F.mapFunctor X Y).Additive) :
    DirectSum (fun i => F.obj (D i)) (F.obj P) :=
  DirectSum.mapResolution F hF S.π S.ι₀ S.diagonal S.offDiagonal
    S.identityBicone.π S.identityBicone.ι S.identity_total

end Map

section Reflect

variable [∀ X Y : B, Preadditive (X ⟶ Y)] [LocallyAdditive B]
  [∀ X Y : B, HasFiniteBiproducts (X ⟶ Y)]

/-- Reflect a product cone through an equivalence on each hom category.
It suffices that its apex and family lie in the image on objects. -/
def DirectSum.ofMap (F : B ⥤ᵖ C) (h : ∀ X Y, (F.mapFunctor X Y).IsEquivalence)
    (T : ProductCone (fun i => F.obj (D i)) (F.obj P)) : DirectSum D P := by
  let π i := (F.mapFunctor P (D i)).objPreimage (T.π i)
  let e {Z : B} (a : Z ⟶ P) (i : J) : F.map (a ≫ π i) ≅ F.map a ≫ T.π i :=
    F.mapComp a (π i) ≪≫ whiskerLeftIso _ ((F.mapFunctor P (D i)).objObjPreimageIso (T.π i))
  refine DirectSum.ofProjections π ?_ ?_
  · intro Z f
    let b := T.lift (Z := F.obj Z) (fun i => F.map (f i))
    let a := (F.mapFunctor Z P).objPreimage b
    refine ⟨a, fun i => ⟨(F.mapFunctor Z (D i)).preimageIso ?_⟩⟩
    exact e a i ≪≫ whiskerRightIso ((F.mapFunctor Z P).objObjPreimageIso b) _ ≪≫ T.liftπ _ i
  · intro a b u
    exact ⟨(F.mapFunctor P P).preimageIso (T.isoMk (f := F.map a) (g := F.map b)
      fun i => (e a i).symm ≪≫ F.map₂Iso (u i) ≪≫ e b i)⟩

/-- A biequivalence reflects finite direct sums. -/
theorem IsBiequivalence.hasFiniteSums {F : B ⥤ᵖ C} (h : IsBiequivalence F)
    (sums : HasFiniteSums C) : HasFiniteSums B := by
  intro n x
  obtain ⟨Q, ⟨q⟩⟩ := sums n (fun i => F.obj (x i))
  obtain ⟨P, ⟨e⟩⟩ := h.onObjects Q
  exact ⟨P, ⟨DirectSum.ofMap F h.onHom (q.transport e).toProductCone⟩⟩

end Reflect

end CatLib.TwoCategory
