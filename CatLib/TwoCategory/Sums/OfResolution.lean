/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Biproducts.Orthogonal
public import CatLib.TwoCategory.Linear
public import CatLib.TwoCategory.Sums

/-! # Direct sums from a resolution of the identity

Orthogonal projections and inclusions give both bilimit properties
when the identity of the apex is a sum of composites through them.
Only the total relation is needed. In particular, the chosen splitting
maps need not satisfy separate triangle identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [LocallyAdditive B] {ι : Type*} [Fintype ι] {D : ι → B} {P : B}
  (π : ∀ i, P ⟶ D i) (ι₀ : ∀ i, D i ⟶ P)
  (diag : ∀ i, ι₀ i ≫ π i ≅ 𝟙 (D i))
  (off : ∀ i j, i ≠ j → IsZero (ι₀ i ≫ π j))
  (s : ∀ i, 𝟙 P ⟶ π i ≫ ι₀ i) (r : ∀ i, π i ≫ ι₀ i ⟶ 𝟙 P)
  (total : ∑ i, s i ≫ r i = 𝟙 (𝟙 P))

include diag off total in
/-- The projections exhibit a bicategorical product. -/
theorem project_isEquivalence_of_resolution (Z : B) [HasFiniteBiproducts (Z ⟶ P)] :
    (project π Z).IsEquivalence := by
  refine Functor.pi'_isEquivalence_of_resolution (fun i => postcomp Z (π i))
    (fun i => postcomp Z (ι₀ i))
    (fun i => associatorNatIsoLeft Z (ι₀ i) (π i) ≪≫
      (postcomposing Z _ _).mapIso (diag i) ≪≫ rightUnitorNatIso Z _)
    (fun i j h f => (LocallyAdditive.isZero_whiskerLeft f (off i j h)).of_iso (α_ _ _ _))
    (fun i => (rightUnitorNatIso Z P).inv ≫ (postcomposing Z P P).map (s i) ≫
      (associatorNatIsoLeft Z (π i) (ι₀ i)).inv)
    (fun i f => (α_ f (π i) (ι₀ i)).hom ≫ f ◁ r i ≫ (ρ_ f).hom) ?_
  intro f
  change ∑ i, ((ρ_ f).inv ≫ f ◁ s i ≫ (α_ f (π i) (ι₀ i)).inv) ≫
    (α_ f (π i) (ι₀ i)).hom ≫ f ◁ r i ≫ (ρ_ f).hom = 𝟙 f
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← LocallyAdditive.whiskerLeft_sum, total, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

include diag off total in
/-- The inclusions exhibit a bicategorical coproduct. -/
theorem restrict_isEquivalence_of_resolution (Z : B) [HasFiniteBiproducts (P ⟶ Z)] :
    (restrict ι₀ Z).IsEquivalence := by
  refine Functor.pi'_isEquivalence_of_resolution (fun i => precomp Z (ι₀ i))
    (fun i => precomp Z (π i))
    (fun i => (associatorNatIsoRight (ι₀ i) (π i) Z).symm ≪≫
      (precomposing _ _ Z).mapIso (diag i) ≪≫ leftUnitorNatIso _ Z)
    (fun i j h f => (LocallyAdditive.isZero_whiskerRight f (off j i h.symm)).of_iso (α_ _ _ _).symm)
    (fun i => (leftUnitorNatIso P Z).inv ≫ (precomposing P P Z).map (s i) ≫
      (associatorNatIsoRight (π i) (ι₀ i) Z).hom)
    (fun i f => (α_ (π i) (ι₀ i) f).inv ≫ r i ▷ f ≫ (λ_ f).hom) ?_
  intro f
  change ∑ i, ((λ_ f).inv ≫ s i ▷ f ≫ (α_ (π i) (ι₀ i) f).hom) ≫
    (α_ (π i) (ι₀ i) f).inv ≫ r i ▷ f ≫ (λ_ f).hom = 𝟙 f
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← LocallyAdditive.sum_whiskerRight, total, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Construct a direct sum, with both universal properties, from
an orthogonal family resolving the identity of the apex. -/
def DirectSum.ofResolution [∀ Z : B, HasFiniteBiproducts (Z ⟶ P)]
    [∀ Z : B, HasFiniteBiproducts (P ⟶ Z)] : DirectSum D P where
  π := π
  ι₀ := ι₀
  diagonal := diag
  offDiagonal := off
  universal Z := project_isEquivalence_of_resolution π ι₀ diag off s r total Z
  couniversal Z := restrict_isEquivalence_of_resolution π ι₀ diag off s r total Z

section Projections

variable [∀ X Y : B, HasFiniteBiproducts (X ⟶ Y)]

/-- For a finite family it suffices to lift 1-cells and to detect
isomorphisms between endomorphisms of the product. In particular the
ambient product need not have been proved full on arbitrary 2-cells. -/
def DirectSum.ofProjections
    (lift : ∀ {Z : B} (f : ∀ i, Z ⟶ D i), ∃ g : Z ⟶ P, ∀ i, Nonempty (g ≫ π i ≅ f i))
    (iso : ∀ a b : P ⟶ P, (∀ i, a ≫ π i ≅ b ≫ π i) → Nonempty (a ≅ b)) :
    DirectSum D P := by
  classical
  choose z hz using fun i j : ι => HasZeroObject.zero (C := D i ⟶ D j)
  let δ (i : ι) : ∀ j, D i ⟶ D j := Function.update (z i) i (𝟙 (D i))
  choose u e using fun i => lift (δ i)
  let h (i : ι) : u i ≫ π i ≅ 𝟙 (D i) := (e i i).some ≪≫ eqToIso (Function.update_self ..)
  have o (i j : ι) (hne : i ≠ j) : IsZero (u i ≫ π j) :=
    (hz i j).of_iso ((e i j).some ≪≫ eqToIso (Function.update_of_ne hne.symm ..))
  let L := fun i => π i ≫ u i
  let k (i : ι) : (⨁ L) ≫ π i ≅ π i :=
    Functor.orthogonalComponentIso (fun i => postcomp P (π i))
      (fun i => postcomp P (u i))
      (fun i => associatorNatIsoLeft P (u i) (π i) ≪≫
        (postcomposing P _ _).mapIso (h i) ≪≫ rightUnitorNatIso P _)
      (fun i j a f => (LocallyAdditive.isZero_whiskerLeft f (o i j a)).of_iso (α_ _ _ _)) π i
  let t := (iso (𝟙 P) (⨁ L) (fun i => λ_ (π i) ≪≫ (k i).symm)).some
  refine DirectSum.ofResolution π u h o (fun i => t.hom ≫ biproduct.π L i)
    (fun i => biproduct.ι L i ≫ t.inv) ?_
  simp only [Category.assoc t.hom, ← Category.assoc (biproduct.π L _) (biproduct.ι L _)]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total,
    Category.id_comp, Iso.hom_inv_id]

/-- A finite product cone gives a direct sum with the same projections. -/
def ProductCone.directSum (p : ProductCone D P) : DirectSum D P :=
  DirectSum.ofProjections p.π (fun f => ⟨p.lift f, fun i => ⟨p.liftπ f i⟩⟩)
    (fun _ _ e => ⟨p.isoMk e⟩)

end Projections

end CatLib.TwoCategory
