/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:42:17 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.PointwiseEquivalence
public import CatLib.TwoCategory.StateSum.Unitary.Functors
public import CatLib.TwoCategory.Unitary.Equivalence

/-! # Unitary modifications and cancellation of unitary naturality

An invertible modification with unitary components transports unitarity
of naturality squares. In a C*-bicategory the unitary polar factors of
a modification between two such transformations form a modification.
The indexing bicategory needs no dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryTransformation
open CategoryTheory Bicategory Pseudofunctor DaggerBicategory
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {J B : Type*} [Bicategory J] [Bicategory B] {F G H : J ⥤ᵖ B}
  {η θ : F ⟶ G}

/-- Evaluate an invertible modification at a vertex. -/
def isoAt (m : η ≅ θ) (j : J) : η.app j ≅ θ.app j where
  hom := m.hom.as.app j
  inv := m.inv.as.app j
  hom_inv_id := congrArg (fun a => a.as.app j) m.hom_inv_id
  inv_hom_id := congrArg (fun a => a.as.app j) m.inv_hom_id

section Dagger
variable [∀ x y : B, DaggerCategory (x ⟶ y)] [DaggerBicategory B]

/-- An isomorphism with unitary components reflects unitary naturality. -/
theorem of_unitary_components (m : η ≅ θ) (u : ∀ j, IsUnitaryIso (isoAt m j))
    (h : unitaryNaturality F G θ) : unitaryNaturality F G η := by
  intro i j f
  have q : η.naturality f = (whiskerLeftIso (F.map f) (isoAt m j) ≪≫ θ.naturality f) ≪≫
      (whiskerRightIso (isoAt m i) (G.map f)).symm := by
    apply Iso.ext
    rw [Iso.trans_hom,Iso.symm_hom,Iso.eq_comp_inv]
    exact (m.hom.as.naturality f).symm
  rw [q]
  exact ((whiskerLeft_unitary _ (u j)).trans (h f)).trans (whiskerRight_unitary (u i) _).symm

/-- A unitary transformation with equivalence components detects
unitarity of the transformation preceding it. -/
theorem of_comp {ψ : G ⟶ H} (u : unitaryNaturality G H ψ)
    (e : ∀ i, Bicategory.IsEquivalence (ψ.app i))
    (h : unitaryNaturality F H (η ≫ ψ)) : unitaryNaturality F G η := by
  intro i j f
  let a := (α_ (F.map f) (η.app j) (ψ.app j)).symm
  let b := whiskerRightIso (η.naturality f) (ψ.app j)
  let c := α_ (η.app i) (G.map f) (ψ.app j) ≪≫
    whiskerLeftIso (η.app i) (ψ.naturality f) ≪≫
    (α_ (η.app i) (ψ.app i) (H.map f)).symm
  have ha : IsUnitaryIso a := (assoc _ _ _).symm
  have hc : IsUnitaryIso c := (assoc _ _ _).trans
    ((whiskerLeft_unitary _ (u f)).trans (assoc _ _ _).symm)
  have hh : IsUnitaryIso (a ≪≫ b ≪≫ c) := h f
  have hb : IsUnitaryIso b := by
    have t := ha.symm.trans (hh.trans hc.symm)
    simpa using t
  apply (e j).whiskerRight_injective
  exact (DaggerBicategory.right (η.naturality f).hom (ψ.app j)).symm.trans hb

end Dagger

section Polar
open CStarCategory CStarBicategory
variable [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear ℂ (x ⟶ y)]
  [∀ x y : B, CStarCategory (x ⟶ y)] [CStarBicategory B]

/-- The unitary polar part of an invertible modification. -/
def polarIso (m : η ≅ θ) (u : unitaryNaturality F G η) (v : unitaryNaturality F G θ) :
    η ≅ θ :=
  StrongTrans.isoMk (fun j => phase (isoAt m j)) fun {i j} f => by
    have sq : whiskerLeftIso (F.map f) (isoAt m j) ≪≫ θ.naturality f =
        η.naturality f ≪≫ whiskerRightIso (isoAt m i) (G.map f) :=
      Iso.ext (m.hom.as.naturality f)
    have t := congrArg (fun a => (phase a).hom) sq
    rw [phase_post _ _ (v f), phase_pre _ (u f), phase_whiskerLeft,
      phase_whiskerRight] at t
    exact t

theorem polarIso_unitary (m : η ≅ θ) (u : unitaryNaturality F G η)
    (v : unitaryNaturality F G θ) (j : J) :
    IsUnitaryIso (isoAt (polarIso m u v) j) :=
  phase_unitary (isoAt m j)

end Polar
end CatLib.TwoCategory.UnitaryTransformation
