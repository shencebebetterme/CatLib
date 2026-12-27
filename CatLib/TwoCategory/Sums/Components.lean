/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Biproduct
/-
1-morphisms out of and between direct sums, by their components.
-/
public import CatLib.TwoCategory.Sums.Adjunction
public import CatLib.CategoryTheory.Biproducts.Orthogonal
public import CatLib.CategoryTheory.Bicategory.AdjunctionTransport

@[expose] public section
/-!
# Components of 1-morphisms between direct sums

* `CatLib.TwoCategory.DirectSum.isoBiproduct`: a 1-morphism out of a sum is the
  biproduct of its parts.
* `CatLib.TwoCategory.DirectSum.hasAdjoints`: a 1-morphism between sums has adjoints if
  its components have them.
* `CatLib.TwoCategory.DirectSum.exists_retract_id`: the objects which the summands
  generate are retracts of the sum.
-/

universe w v u

open CategoryTheory Bicategory Limits

namespace CatLib.TwoCategory.DirectSum

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyAdditive B] [∀ X Y : B, HasFiniteBiproducts (X ⟶ Y)]
  {J : Type*} [Fintype J] {x : J → B} {P : B} (S : DirectSum x P)

/-- Restricting the formal sum of extensions recovers the given component. -/
noncomputable def inclusionBiproduct {W : B} (g : ∀ j, x j ⟶ W) (i : J) :
    S.ι₀ i ≫ (⨁ fun j => S.π j ≫ g j) ≅ g i :=
  Functor.orthogonalComponentIso (fun i => precomp W (S.ι₀ i)) (fun i => precomp W (S.π i))
    (fun i => (associatorNatIsoRight (S.ι₀ i) (S.π i) W).symm ≪≫
      (precomposing _ _ W).mapIso (S.diagonal i) ≪≫ leftUnitorNatIso _ W)
    (fun a b h f =>
      (LocallyAdditive.isZero_whiskerRight f (S.offDiagonal b a h.symm)).of_iso (α_ _ _ _).symm)
    g i

/-- A 1-morphism out of a sum is the biproduct of its parts on the summands. -/
noncomputable def isoBiproduct {W : B} (g : P ⟶ W) : g ≅ ⨁ fun j => S.π j ≫ S.ι₀ j ≫ g :=
  S.toCoproductCocone.isoMk fun i => (S.inclusionBiproduct (fun j => S.ι₀ j ≫ g) i).symm

/-- A 1-morphism out of a sum has adjoints if its composites with the inclusions have them. -/
theorem hasAdjoints_of_incl {W : B} (g : P ⟶ W) (h : ∀ j, HasBothAdjoints (S.ι₀ j ≫ g)) :
    HasBothAdjoints g := by
  have (j : J) := (h j).1
  have (j : J) := (h j).2
  let g₁ j := rightAdjoint (S.ι₀ j ≫ g)
  let g₂ j := leftAdjoint (S.ι₀ j ≫ g)
  let p := S.toProductCone
  exact .ofAdjunctions
    ((p.leftAdjunctionOfProjections (p.lift g₁) fun j =>
      (Bicategory.Adjunction.ofIsLeftAdjoint _).ofIsoRight (p.liftπ g₁ j).symm).ofIsoLeft (S.isoBiproduct g).symm)
    ((p.rightAdjunctionOfProjections (p.lift g₂) fun j =>
      (Bicategory.Adjunction.ofIsRightAdjoint _).ofIsoLeft (p.liftπ g₂ j).symm).ofIsoRight (S.isoBiproduct g).symm)

/-- **A 1-morphism between sums has adjoints if its components have them.** -/
theorem hasAdjoints {I : Type*} [Fintype I] {y : I → B} {Q : B} (T : DirectSum y Q) (g : P ⟶ Q)
    (h : ∀ j i, HasBothAdjoints (S.ι₀ j ≫ g ≫ T.π i)) : HasBothAdjoints g := by
  have h' (i : I) := S.hasAdjoints_of_incl (g ≫ T.π i) fun j => h j i
  have (i : I) := (h' i).1
  have (i : I) := (h' i).2
  exact .ofAdjunctions (T.toProductCone.rightAdjunctionOfProjections g fun _ => Bicategory.Adjunction.ofIsLeftAdjoint _)
    (T.toProductCone.leftAdjunctionOfProjections g fun _ => Bicategory.Adjunction.ofIsRightAdjoint _)

omit [Fintype J] in
include S in
/-- An object whose identity is a retract of a sum of composites through summands is a retract of
the sum. -/
theorem exists_retract_id {y : B} {T : Type*} [Fintype T] {a : T → J} {f : ∀ t, y ⟶ x (a t)}
    {g : ∀ t, x (a t) ⟶ y} {s : ∀ t, 𝟙 y ⟶ f t ≫ g t} {r : ∀ t, f t ≫ g t ⟶ 𝟙 y}
    (h : ∑ t, s t ≫ r t = 𝟙 (𝟙 y)) :
    Nonempty (CatLib.TwoCategory.Condensation P y) := by
  let F (t : T) := f t ≫ S.ι₀ (a t)
  let G (t : T) := S.π (a t) ≫ g t
  let e (t : T) : F t ≫ G t ≅ f t ≫ g t :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (S.diagonal (a t)) _ ≪≫ λ_ _)
  refine ⟨CatLib.TwoCategory.Condensation.ofResolution (f := F) (g := G)
    (fun t => s t ≫ (e t).inv) (fun t => (e t).hom ≫ r t) ?_⟩
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

end CatLib.TwoCategory.DirectSum
