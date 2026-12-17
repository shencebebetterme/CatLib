/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:59 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.WireGenerators
public import CatLib.RepresentationTheory.OrientedBrauer.Rigidity

/-! # Matchings span the oriented Brauer presentation

Use the relations in the presentation to read a formal composite
as a linear circuit. Straightening this circuit on the empty row
expresses any morphism out of the tensor unit as a linear combination
of matched cups. Bending input strands gives the reduction for
arbitrary source and target.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k : Type u} [CommRing k] {t : k} {σ : Option k}

theorem encodes_term (t : k) {a b : Boundary} (g : Term k σ a b) :
    Encodes (diagram (x := (⟨a⟩ : Word t σ)) (y := ⟨b⟩) g) := by
  induction g with
  | ident x => exact Encodes.id (⟨x⟩ : Word t σ)
  | comp _ _ i j => exact i.comp j
  | parallel _ _ i j => exact i.tensor j
  | @zero x y => exact Encodes.zero (⟨x⟩ : Word t σ) ⟨y⟩
  | add _ _ i j => exact i.add j
  | scale c _ i => exact i.smul c
  | assoc x y z => exact (Encodes.associator (⟨x⟩ : Word t σ) ⟨y⟩ ⟨z⟩).1
  | unassoc x y z => exact (Encodes.associator (⟨x⟩ : Word t σ) ⟨y⟩ ⟨z⟩).2
  | left x => exact (Encodes.leftUnitor (⟨x⟩ : Word t σ)).1
  | unleft x => exact (Encodes.leftUnitor (⟨x⟩ : Word t σ)).2
  | right x => exact (Encodes.rightUnitor (⟨x⟩ : Word t σ)).1
  | unright x => exact (Encodes.rightUnitor (⟨x⟩ : Word t σ)).2
  | cross x y => exact Encodes.braid (⟨x⟩ : Word t σ) ⟨y⟩
  | cup => exact Encodes.cup t σ
  | cap => exact Encodes.cap t σ
  | form h => exact (Encodes.form t σ h).1
  | unform h => exact (Encodes.form t σ h).2

theorem encodes_all {X Y : Word t σ} (f : X ⟶ Y) : Encodes f := by
  obtain ⟨g⟩ := f
  exact encodes_term t g

/-- The right-associated output row. -/
def rowIso (Y : Word t σ) :
    Y ≅ word t σ (prepend σ Y.boundary []) :=
  (ρ_ Y).symm ≪≫ flatten t σ Y.boundary []

/-- Flattening the output sends every morphism out of the unit to the span of cups. -/
theorem in_cups {Y : Word t σ} (f : 𝟙_ (Word t σ) ⟶ Y) :
    f ≫ (rowIso Y).hom ∈ cups t σ (prepend σ Y.boundary []) := by
  have e : (𝟙 (word t σ [])) ∈ cups t σ [] :=
    value_mem (t := t) (σ := σ) .nil
  have h := (encodes_all f []).preserves e
  change 𝟙 _ ≫ (λ_ (𝟙_ (Word t σ))).inv ≫ f ▷ 𝟙_ _ ≫
    (flatten t σ Y.boundary []).hom ∈ _ at h
  have eq : (λ_ (𝟙_ (Word t σ))).inv = (ρ_ (𝟙_ (Word t σ))).inv := by monoidal_coherence
  rw [Category.id_comp, eq, ← rightUnitor_inv_naturality_assoc] at h
  exact h

/-- The canonical matching diagrams span the flattened boundary. -/
theorem cups_top (Y : Word t σ) : cups t σ (prepend σ Y.boundary []) = ⊤ := by
  apply top_unique
  intro f _
  have h := in_cups (f ≫ (rowIso Y).inv)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h

end CatLib.OrientedBrauer
