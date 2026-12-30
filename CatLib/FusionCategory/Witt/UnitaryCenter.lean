/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:55:41 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Morita
public import CatLib.FusionCategory.Unitarity.DeligneHilbert
public import CatLib.FusionCategory.Witt.SurfaceDefects

/-! # Unitary common centers and folded products

A Lagrangian algebra on a unitarizable category gives a presentation as
the Drinfeld center of an actual unitary fusion category. Applied to a
folded product, this gives the common-center criterion inside the
unitarizable part of the Witt group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter GradedHilbert TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {X Y Z : Model ℂ}

/-- Unitarizability of a braided product is equivalent to unitarizability of
both complementary factors. -/
theorem Product.unitaryModel_iff (p : Product X Y Z) :
    Nonempty (UnitaryModel Z.C) ↔ Nonempty (UnitaryModel X.C) ∧ Nonempty (UnitaryModel Y.C) := by
  have e : IsBraidedEquivalent ℂ (X.tensor Y).C Z.C :=
    (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨p.equivalence⟩
  exact e.isTensorEquivalent.unitaryModel_iff.symm.trans
    (UnitaryModel.deligneProduct_iff (C := X.C) (D := Y.C))

/-- A single-center presentation with a unitary base. -/
def IsUnitaryCenter (X : Model ℂ) : Prop :=
  ∃ (B : Type 1) (_ : Category.{0} B) (_ : UFC B),
    Nonempty (LinearBraidedEquivalence ℂ X.C (Center B))

/-- The two intrinsic conditions for a unitary center are unitarizability
and the existence of a Lagrangian algebra. -/
theorem isUnitaryCenter_iff (X : Model ℂ) :
    IsUnitaryCenter X ↔ Nonempty (UnitaryModel X.C) ∧ HasLagrangian X := by
  rw [← isCenter_iff_hasLagrangian]
  constructor
  · rintro ⟨B,c,u,e⟩
    exact ⟨((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr e).isTensorEquivalent.unitaryModel_iff.mpr
      (unitaryModel_of_unitary B), ⟨B,c,inferInstance,e⟩⟩
  · rintro ⟨u,B,c,f,⟨e⟩⟩
    have t : IsBraidedEquivalent ℂ X.C (Center B) :=
      (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨e⟩
    obtain ⟨V⟩ := UnitaryModel.of_center (t.isTensorEquivalent.unitaryModel u)
    obtain ⟨w⟩ :=
      (HaveEquivalentCenters.ofTensorEquivalence (k := ℂ)
        V.tensorEquivalence).nonempty_linearBraidedEquivalence
    exact ⟨V.Category,inferInstance,inferInstance,⟨e.trans w.symm⟩⟩

/-- A folded product has a unitary-center presentation precisely when both
factors are unitarizable and their Witt classes agree. -/
theorem Product.isUnitaryCenter_iff (p : Product X Y.reverse Z) :
    IsUnitaryCenter Z ↔ (Nonempty (UnitaryModel X.C) ∧ Nonempty (UnitaryModel Y.C)) ∧
      classOf X = classOf Y := by
  rw [Witt.isUnitaryCenter_iff, p.unitaryModel_iff, p.hasLagrangian_iff_class_eq]

/-- Witt equality of unitarizable factors admits complementary embeddings
into the center of an actual unitary fusion category. -/
theorem class_eq_iff_unitary_commonCenter
    (hx : Nonempty (UnitaryModel X.C)) (hy : Nonempty (UnitaryModel Y.C)) :
    classOf X = classOf Y ↔
      ∃ (B : Type 1) (_ : Category.{0} B) (_ : UFC B),
        Nonempty (Product X Y.reverse (center ℂ B)) := by
  let p := X.tensorProduct Y.reverse
  constructor
  · intro h
    obtain ⟨B,c,f,⟨e⟩⟩ := p.isUnitaryCenter_iff.mpr ⟨⟨hx,hy⟩,h⟩
    exact ⟨B,c,f,⟨p.postcompose (Z' := center ℂ B) e⟩⟩
  · rintro ⟨B,c,f,w⟩
    exact (class_eq_iff_commonCenter X Y).mpr ⟨B,c,inferInstance,w⟩

end CatLib.Witt
