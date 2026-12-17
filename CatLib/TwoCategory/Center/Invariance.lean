/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:10:20 +08:00
-/
module

public import CatLib.TwoCategory.Center.Bitorsor
public import CatLib.TwoCategory.Center.Monodromy
public import CatLib.TwoCategory.Gray.Braided.Preservation

/-! # Bitorsors preserve the braided scalar center

The ambient scalar 2-cells may be nontrivial. To identify the actual
modifications we compare their source cochains and their scalar entries.
This also checks both hexagons, including the nonzero compositor cell.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G H K P : Type*} [Group G] [Group H] [AddCommGroup K]

private theorem iso_heq {x y x' y' : Z₁ H K} {f g : x ⟶ y} {u v : x' ⟶ y'}
    (i : f ≅ g) (j : u ≅ v) (hx : x = x') (hy : y = y')
    (hc : ∀ h, f.cmp () () h = u.cmp () () h) (ha : i.hom.app () = j.hom.app ()) :
    HEq i j := by
  apply scalarIso_heq i j hx hy (funext fun _ => funext fun _ => funext hc) _ ha
  rw [← gauge_eq i.hom, ← gauge_eq j.hom]
  exact funext fun _ => funext fun _ => funext hc

variable (e : G ≃* H)
local notation "F" => (transport e K)

/-- The image of the entire first hexagon cell. -/
theorem transport_R (X Y Z : Z₁ G K) :
    HEq ((F).map₂Iso (hexagons.R X Y Z))
      (hexagons.R ((F).obj X) ((F).obj Y) ((F).obj Z)) := by
  apply iso_heq
  · change (F).obj (product X (product Y Z)) = product _ (product _ _)
    rw [transport_product, transport_product]
  · change (F).obj (product (product Y Z) X) = product (product _ _) _
    rw [transport_product, transport_product]
  · intro h
    change commutator X (product Y Z).label (e.symm h) =
      commutator ((F).obj X) (product ((F).obj Y) ((F).obj Z)).label h
    rw [← transport_product, transport_commutator]
  · change X.cell () () () Y.label.val Z.label.val =
      X.cell () () () (e.symm (e Y.label.val)) (e.symm (e Z.label.val))
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-- The image of the entire second hexagon cell. -/
theorem transport_S (X Y Z : Z₁ G K) :
    HEq ((F).map₂Iso (hexagons.S X Y Z))
      (hexagons.S ((F).obj X) ((F).obj Y) ((F).obj Z)) := by
  apply iso_heq
  · change (F).obj (product (product X Y) Z) = product (product _ _) _
    rw [transport_product, transport_product]
  · change (F).obj (product Z (product X Y)) = product _ (product _ _)
    rw [transport_product, transport_product]
  · intro h
    change commutator (product X Y) Z.label (e.symm h) =
      commutator (product ((F).obj X) ((F).obj Y)) ((F).obj Z).label h
    rw [← transport_product, transport_commutator]
  · rfl

/-- Braided center invariance for the scalar model under a bitorsor.
The inverse transport is given by the inverse group isomorphism. -/
def Bitorsor.braidedCenters (B : Bitorsor G H P) (p : P) (K : Type*) [AddCommGroup K] :
    Gray.StrictBraidedEquivalence (braiding (G := G) (K := K))
      (braiding (G := H) (K := K)) where
  equiv := B.centers p K
  mapId _ := ⟨rfl, rfl⟩
  mapComp _ _ := ⟨rfl, rfl⟩
  monoidal := {
    unit := transport_unit (B.iso p) K
    tensor := transport_tensor (B.iso p) K
    crossing := transport_cross (B.iso p) }
  slide := transport_slide_heq (B.iso p)
  hexagonR := transport_R (B.iso p)
  hexagonS := transport_S (B.iso p)

/-- Individual monodromy contractions are detected and reflected. -/
theorem transport_centralizes (X Y : Z₁ G K) :
    Centralizes ((F).obj X) ((F).obj Y) ↔ Centralizes X Y := by
  simp only [centralizes_iff, transport_commutator]
  constructor
  · intro h a
    simpa using h (e a)
  · exact fun h a => h (e.symm a)

/-- The obstruction to transparency is unchanged by a change of presentation. -/
theorem transport_transparent (X : Z₁ G K) :
    (∀ Y, Centralizes ((F).obj X) Y) ↔ ∀ Y, Centralizes X Y := by
  constructor
  · exact fun h Y => (transport_centralizes e X Y).mp (h _)
  · intro h Y
    have hy : (F).obj ((transport e.symm K).obj Y) = Y :=
      congrArg (fun T : Z₁ H K ⥤ᵖ Z₁ H K => T.obj Y) (transport_inverse e.symm K)
    rw [← hy]
    exact (transport_centralizes e X _).mpr (h _)

end CatLib.TwoCategory.HigherCenter
