/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:48:40 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.TargetAction
public import CatLib.TwoCategory.StateSum.Pivotal.FoldScalar

/-! # Rotating the folds on identity strands

Moving a coupon on the identity across an adjoint strand exchanges a
right trace with a left trace. The fold adjunctions of Douglas–Reutter C5
therefore give the circular trace comparison for identity strands directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
variable {B : Type*} [Bicategory B] {X Y : B} {f g : X ⟶ Y}
  {C : Type*} [Bicategory C] {P : Planar B}

/-- A pseudofunctor carries the target action to the action of the mapped region. -/
theorem map_targetAction (T : B ⥤ᵖ C) (f : X ⟶ Y) (z : 𝟙 Y ⟶ 𝟙 Y) :
    T.map₂ (targetAction f z) = targetAction (T.map f) (mapRegion T z) := by
  rw [targetAction, T.map₂_comp, T.map₂_comp, T.map₂_whisker_left, T.map₂_right_unitor]
  apply (cancel_epi (T.map₂ (ρ_ f).hom)).mp
  rw [← Category.assoc, ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id, T.map₂_right_unitor]
  simp [targetAction, mapRegion]

/-- Cyclicity makes the left trace of a target action invariant under isomorphism. -/
theorem Planar.left_target_iso (P : Planar B) (i : f ≅ g) (z : 𝟙 Y ⟶ 𝟙 Y) :
    (P.dual f).left (targetAction f z) = (P.dual g).left (targetAction g z) := by
  have h := P.cyclic_left (targetAction f z ≫ i.hom) i.inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, targetAction_naturality,
    Iso.inv_hom_id_assoc] at h
  exact h

namespace Compatible
variable (c : Compatible P)
include c

/-- Reversing `f` moves a coupon on the source identity to the target
of `f*` and exchanges the planar traces. -/
theorem rotate_source (f : X ⟶ Y) (z : 𝟙 X ⟶ 𝟙 X) :
    (P.dual f).right (sourceAction z f) =
      (P.dual (P.dual f).star).left (targetAction (P.dual f).star z) := by
  rw [(c.flip f).left]
  change _ = (P.dual f).back.unit ≫ targetAction (P.dual f).star z ▷ f ≫ (P.dual f).out.counit
  rw [targetAction_whiskerRight]
  rfl

/-- The same rotation may use any 1-cell isomorphic to the chosen adjoint. -/
theorem rotate_source_iso {g : Y ⟶ X} (i : (P.dual f).star ≅ g) (z : 𝟙 X ⟶ 𝟙 X) :
    (P.dual f).right (sourceAction z f) = (P.dual g).left (targetAction g z) :=
  (c.rotate_source f z).trans (P.left_target_iso i z)

/-- Closing a mapped identity coupon with the cup agrees with transfer
along an evaluation whose adjoint is that cup. -/
theorem close_eq_transfer {T : B ⥤ᵖ B} (s : Preserves P T)
    {e : T.obj X ⟶ Y} {i : Y ⟶ T.obj X} (h : (P.dual e).star ≅ i)
    (z : 𝟙 X ⟶ 𝟙 X) : close P T i z = P.transfer e (mapRegion T z) := by
  rw [Planar.transfer, c.rotate_source_iso h, close, (c.comp _ _).left, Ambi.comp_left,
    (s _).left, Ambi.map_left, (c.identity X).left, Ambi.identity_left]
  rfl

end Compatible

namespace Surface.FoldAdjoints
variable [Strict B] {G : MonoidStructure B} {S : Surface G} (d : S.FoldAdjoints)
include d

/-- For a coupon on the identity, the front cup and front cap closures
agree by the adjunction of the negative evaluation. -/
theorem front_eq (z : 𝟙 X ⟶ 𝟙 X) : S.front z = S.frontCap z := by
  rw [S.frontCap_transfer]
  exact S.compatible.close_eq_transfer (S.left _) (d.negative X) z

/-- For a coupon on the identity, the back cup and back cap closures
agree by the adjunction of the positive evaluation. -/
theorem back_eq (z : 𝟙 X ⟶ 𝟙 X) : S.back z = S.backCap z := by
  rw [S.backCap_transfer]
  exact S.compatible.close_eq_transfer (S.right _) (d.positive X) z

end Surface.FoldAdjoints
end CatLib.TwoCategory.StateSum
